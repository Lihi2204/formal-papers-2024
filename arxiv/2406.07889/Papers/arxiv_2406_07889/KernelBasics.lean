module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. L. S. Prakasa Rao, "Nonparametric
   estimation of linear multiplier for processes driven by a bifractional Brownian motion",
   arXiv:2406.07889, https://arxiv.org/abs/2406.07889. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by or affiliation with the original authors is implied. See
   Papers/arxiv-2406.07889/README.md.
-/

public import Papers.arxiv_2406_07889.Defs

import PaperLib.Probability.StochasticIntegration.BifractionalKernel.Basic
import PaperLib.Probability.StochasticIntegration.BifractionalKernel.SingularPositivity
import PaperLib.Probability.StochasticIntegration.BifractionalWiener
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Compactly Supported Kernels, Moment Conditions, Affine Scaling, and Bifractional Variance

Integrability, existence of `k`-th order compactly supported kernels for every `k : ℕ`, positivity
of the singular asymptotic variance `singularKernelVar H K G`, affine kernel change-of-variables
identities, and regular-plus-singular variance decomposition for bifractional Wiener integrals of
scaled kernels.

## Main declarations

* `Papers.«arxiv-2406.07889».IsCompactKernel`: projection, boundedness, `L¹`, `L²`, polynomial and
  fractional moment integrability, and `singularKernelVar_pos`.
* `Papers.«arxiv-2406.07889».IsOrderKernel` and
  `Papers.«arxiv-2406.07889».exists_isOrderKernel`: API for higher-order kernels and explicit
  construction of a bounded measurable step kernel on `[-1, 1]` for every order `k : ℕ`.
* `Papers.«arxiv-2406.07889».integral_kernel_mul_eq` and
  `Papers.«arxiv-2406.07889».integral_revKernel_mul_eq`: exact change-of-variables identities for
  forward and reversed kernel convolutions on `[0, T]`.
* `Papers.«arxiv-2406.07889».variance_wienerIntegralL2_kernel_eq`,
  `Papers.«arxiv-2406.07889».variance_wienerIntegralL2_kernel_le`,
  `Papers.«arxiv-2406.07889».variance_wienerIntegralL2_revKernel_le`, and
  `Papers.«arxiv-2406.07889».tendsto_scaled_variance_wienerIntegralL2_kernel`: exact
  regular-plus-singular variance decomposition, uniform interior variance bounds, and singular
  variance convergence.

## Source correspondence

* `main.tex` (arXiv:2406.07889v1), Sections 4–6 (`(A₂)`–`(A₃)`,
  bounds on `I₃`, singular variance `σ²_{H,K}`, and reversed-argument kernel in Section 6).

## Formalization notes

* In `variance_wienerIntegralL2_kernel_eq` and `singularKernelVar_pos`, the second partial
  derivative `bifbmSecondDerivKernel` carries `+ β_{H,K} |u - v|^{2HK - 2}` with positive sign on
  `β_{H,K}`, and on `(0, T)` the regular cross-term scales as `φ^{2 - 2HK} → 0`, leaving the
  positive singular integral `singularKernelVar H K G` as the exact limit.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Matrix NNReal Real Topology

namespace Papers.arxiv_2406_07889

/-! ### API, integrability, and singular positivity for compact kernels -/

namespace IsCompactKernel

/-- Strict negativity of the left support endpoint `A < 0`. -/
theorem A_neg {A B : ℝ} {G : ℝ → ℝ} (hG : IsCompactKernel A B G) : A < 0 :=
  (isCompactKernel_iff A B G |>.mp hG).1

/-- Strict positivity of the right support endpoint `0 < B`. -/
theorem B_pos {A B : ℝ} {G : ℝ → ℝ} (hG : IsCompactKernel A B G) : 0 < B :=
  (isCompactKernel_iff A B G |>.mp hG).2.1

/-- Measurability of a compact kernel `G`. -/
theorem measurable {A B : ℝ} {G : ℝ → ℝ} (hG : IsCompactKernel A B G) : Measurable G :=
  (isCompactKernel_iff A B G |>.mp hG).2.2.1

/-- Global uniform bound on `|G u|` for a compact kernel `G`. -/
theorem exists_bound {A B : ℝ} {G : ℝ → ℝ} (hG : IsCompactKernel A B G) :
    ∃ M, ∀ u : ℝ, |G u| ≤ M :=
  (isCompactKernel_iff A B G |>.mp hG).2.2.2.1

/-- Support inclusion `Function.support G ⊆ Icc A B`. -/
theorem support_subset {A B : ℝ} {G : ℝ → ℝ} (hG : IsCompactKernel A B G) :
    Function.support G ⊆ Icc A B :=
  (isCompactKernel_iff A B G |>.mp hG).2.2.2.2.1

/-- Normalization `∫ u in A..B, G u = 1`. -/
theorem integral_Icc_eq_one {A B : ℝ} {G : ℝ → ℝ} (hG : IsCompactKernel A B G) :
    ∫ u in A..B, G u = 1 :=
  (isCompactKernel_iff A B G |>.mp hG).2.2.2.2.2

/-- A compact kernel vanishes outside `[A, B]`. -/
theorem eq_zero_of_notMem_Icc {A B : ℝ} {G : ℝ → ℝ} (hG : IsCompactKernel A B G) {u : ℝ}
    (hu : u ∉ Icc A B) : G u = 0 :=
  Function.notMem_support.mp fun hs ↦ hu (hG.support_subset hs)

/-- Reversing the argument of a compact kernel `G` on `[A, B]` gives a compact kernel on
`[-B, -A]`. -/
theorem neg {A B : ℝ} {G : ℝ → ℝ} (hG : IsCompactKernel A B G) :
    IsCompactKernel (-B) (-A) (fun u ↦ G (-u)) := by
  refine (isCompactKernel_iff _ _ _).mpr ⟨neg_lt_zero.mpr hG.B_pos, neg_pos.mpr hG.A_neg,
    hG.measurable.comp measurable_neg, ?_, ?_, ?_⟩
  · obtain ⟨M, hM⟩ := hG.exists_bound
    exact ⟨M, fun u ↦ hM (-u)⟩
  · intro u hu
    have hmem : -u ∈ Icc A B := hG.support_subset (Function.mem_support.mpr hu)
    exact ⟨neg_le.mp hmem.2, le_neg.mp hmem.1⟩
  · rw [intervalIntegral.integral_comp_neg, neg_neg, neg_neg]
    exact hG.integral_Icc_eq_one

/-- Any a.e. strongly measurable function bounded on `[A, B]` multiplied by `G` is Lebesgue
integrable on `ℝ`. -/
theorem integrable_mul_of_bdd {A B M : ℝ} {G f : ℝ → ℝ} (hG : IsCompactKernel A B G)
    (hf_meas : AEStronglyMeasurable f volume) (hf_bdd : ∀ u ∈ Icc A B, |f u| ≤ M) :
    Integrable (fun u : ℝ ↦ G u * f u) volume := by
  obtain ⟨MG, hMG⟩ := hG.exists_bound
  have hMG0 : 0 ≤ MG := (abs_nonneg _).trans (hMG 0)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hf_bdd 0 ⟨hG.A_neg.le, hG.B_pos.le⟩)
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ G u * f u) volume :=
    hG.measurable.aestronglyMeasurable.mul hf_meas
  have hfin : volume (Icc A B) ≠ ⊤ := measure_Icc_lt_top.ne
  have hdom : Integrable (fun u : ℝ ↦ (Icc A B).indicator (fun _ ↦ MG * M) u) volume :=
    (integrableOn_const hfin (C := MG * M)).integrable_indicator measurableSet_Icc
  refine hdom.mono' hmeas (.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases hu : u ∈ Icc A B
  · rw [Set.indicator_of_mem hu, abs_mul]
    exact mul_le_mul (hMG u) (hf_bdd u hu) (abs_nonneg _) hMG0
  · rw [Set.indicator_of_notMem hu, hG.eq_zero_of_notMem_Icc hu, zero_mul, abs_zero]

/-- `G` is Lebesgue integrable on `ℝ`. -/
theorem integrable {A B : ℝ} {G : ℝ → ℝ} (hG : IsCompactKernel A B G) : Integrable G volume := by
  simpa only [mul_one] using
    hG.integrable_mul_of_bdd (f := fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const
      (fun _ _ ↦ by norm_num : ∀ u ∈ Icc A B, |(1 : ℝ)| ≤ 1)

/-- Full-line integral `∫ u : ℝ, G u = 1` for a compact kernel. -/
theorem integral_eq_one {A B : ℝ} {G : ℝ → ℝ} (hG : IsCompactKernel A B G) :
    ∫ u : ℝ, G u = 1 := by
  have hAB : A ≤ B := (hG.A_neg.trans hG.B_pos).le
  rw [← hG.integral_Icc_eq_one, intervalIntegral.integral_of_le hAB,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦
    hG.eq_zero_of_notMem_Icc hu).symm

/-- Polynomial moment integrability `u ↦ u ^ m * G u` on `ℝ`. -/
theorem integrable_mul_pow {A B : ℝ} {G : ℝ → ℝ} (hG : IsCompactKernel A B G) (m : ℕ) :
    Integrable (fun u : ℝ ↦ u ^ m * G u) volume := by
  have hint : Integrable (fun u : ℝ ↦ G u * u ^ m) volume :=
    hG.integrable_mul_of_bdd (by fun_prop) fun u hu ↦ by
      rw [abs_pow]
      have hu_le : |u| ≤ max |A| |B| := abs_le.mpr
        ⟨by linarith [neg_abs_le A, le_max_left |A| |B|, hu.1],
         hu.2.trans ((le_abs_self B).trans (le_max_right _ _))⟩
      exact pow_le_pow_left₀ (abs_nonneg u) hu_le m
  simpa only [mul_comm (G _)] using hint

/-- Absolute fractional moment integrability `u ↦ |u| ^ p * |G u|` on `ℝ` for `0 ≤ p`. -/
theorem integrable_mul_rpow_abs {A B p : ℝ} {G : ℝ → ℝ} (hG : IsCompactKernel A B G)
    (hp : 0 ≤ p) :
    Integrable (fun u : ℝ ↦ |u| ^ p * |G u|) volume := by
  let R : ℝ := max |A| |B|
  have hR : 0 ≤ R := (abs_nonneg A).trans (le_max_left _ _)
  obtain ⟨MG, hMG⟩ := hG.exists_bound
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ |u| ^ p * |G u|) volume :=
    ((continuous_abs.rpow_const fun _ ↦ Or.inr hp).measurable.mul
      (continuous_abs.measurable.comp hG.measurable)).aestronglyMeasurable
  have hfin : volume (Icc A B) ≠ ⊤ := measure_Icc_lt_top.ne
  have hdom : Integrable (fun u : ℝ ↦ (Icc A B).indicator (fun _ ↦ R ^ p * MG) u) volume :=
    (integrableOn_const hfin (C := R ^ p * MG)).integrable_indicator measurableSet_Icc
  refine hdom.mono' hmeas (.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases hu : u ∈ Icc A B
  · rw [Set.indicator_of_mem hu, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) p),
      abs_abs]
    have hu_le : |u| ≤ R := abs_le.mpr
      ⟨by linarith [neg_abs_le A, le_max_left |A| |B|, hu.1],
       hu.2.trans ((le_abs_self B).trans (le_max_right _ _))⟩
    exact mul_le_mul (Real.rpow_le_rpow (abs_nonneg u) hu_le hp) (hMG u) (abs_nonneg _)
      (Real.rpow_nonneg hR p)
  · rw [Set.indicator_of_notMem hu, hG.eq_zero_of_notMem_Icc hu, abs_zero, mul_zero, abs_zero]

/-- Any compact kernel belongs to `L²(ℝ)`. -/
theorem memLp_two {A B : ℝ} {G : ℝ → ℝ} (hG : IsCompactKernel A B G) : MemLp G 2 volume := by
  obtain ⟨MG, hMG⟩ := hG.exists_bound
  have hMG0 : 0 ≤ MG := (abs_nonneg _).trans (hMG 0)
  rw [memLp_two_iff_integrable_sq hG.measurable.aestronglyMeasurable]
  have hsq : (fun u : ℝ ↦ G u ^ 2) = fun u : ℝ ↦ G u * G u := funext fun u ↦ sq (G u)
  rw [hsq]
  exact hG.integrable_mul_of_bdd hG.measurable.aestronglyMeasurable fun u _ ↦ hMG u

/-- Square-integrability `∫ u, |G u| ^ 2 < ∞` on `ℝ` for any compact kernel `G`. -/
theorem integrable_abs_sq {A B : ℝ} {G : ℝ → ℝ} (hG : IsCompactKernel A B G) :
    Integrable (fun u : ℝ ↦ |G u| ^ 2) volume := by
  simpa only [sq_abs] using hG.memLp_two.integrable_sq

/-- Weighted square-integrability `u ↦ |u ^ m * G u| ^ 2` on `ℝ` for every `m : ℕ`. -/
theorem integrable_abs_pow_mul_sq {A B : ℝ} {G : ℝ → ℝ} (hG : IsCompactKernel A B G) (m : ℕ) :
    Integrable (fun u : ℝ ↦ |u ^ m * G u| ^ 2) volume := by
  have heq : (fun u : ℝ ↦ |u ^ m * G u| ^ 2) = fun u : ℝ ↦ G u * (G u * u ^ (2 * m)) := by
    ext u
    rw [sq_abs, pow_mul']
    ring
  obtain ⟨MG, hMG⟩ := hG.exists_bound
  have hMG0 : 0 ≤ MG := (abs_nonneg _).trans (hMG 0)
  let R : ℝ := max |A| |B|
  rw [heq]
  refine hG.integrable_mul_of_bdd (M := MG * R ^ (2 * m))
    (hG.measurable.aestronglyMeasurable.mul (by fun_prop)) fun u hu ↦ ?_
  rw [abs_mul, abs_pow]
  have hu_le : |u| ≤ R := abs_le.mpr
    ⟨by linarith [neg_abs_le A, le_max_left |A| |B|, hu.1],
     hu.2.trans ((le_abs_self B).trans (le_max_right _ _))⟩
  exact mul_le_mul (hMG u) (pow_le_pow_left₀ (abs_nonneg u) hu_le _) (by positivity) hMG0

/-- Strict positivity of the singular asymptotic variance `singularKernelVar H K G > 0` for any
compact kernel `G` with `0 < H < 1`, `0 < K ≤ 1`, and `1 / 2 < H * K`. -/
theorem singularKernelVar_pos {H K A B : ℝ} {G : ℝ → ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K) (hG : IsCompactKernel A B G) :
    0 < singularKernelVar H K G := by
  have hbeta : 0 < bifbmKernelBeta H K := bifbmKernelBeta_pos hH0 hK0 hHK
  have hHK1 : H * K < 1 := by nlinarith
  have hne : ¬ G =ᵐ[volume] 0 := by
    intro hzero
    have h0 : ∫ u : ℝ, G u = 0 := by
      rw [integral_congr_ae hzero]
      exact integral_zero ℝ ℝ
    rw [hG.integral_eq_one] at h0
    norm_num at h0
  have hint_pos := integral_prod_mul_abs_sub_rpow_pos hHK hHK1 hG.integrable hG.memLp_two hne
  rw [singularKernelVar_def]
  exact mul_pos hbeta (by simpa only [mul_assoc] using hint_pos)

end IsCompactKernel

/-! ### API and existence of `k`-th order compact kernels -/

namespace IsOrderKernel

/-- Underlying compact kernel property `(A₂)`. -/
theorem isCompactKernel {k : ℕ} {A B : ℝ} {G : ℝ → ℝ} (hG : IsOrderKernel k A B G) :
    IsCompactKernel A B G :=
  (isOrderKernel_iff k A B G |>.mp hG).1

/-- Vanishing moment condition `(A₃)`: `∫ u : ℝ, u ^ j * G u = 0` for `1 ≤ j ≤ k`. -/
theorem integral_pow_mul_eq_zero {k : ℕ} {A B : ℝ} {G : ℝ → ℝ} (hG : IsOrderKernel k A B G)
    {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    ∫ u : ℝ, u ^ j * G u = 0 :=
  (isOrderKernel_iff k A B G |>.mp hG).2 j (Finset.mem_Icc.mpr ⟨hj1, hjk⟩)

/-- Reversing the argument of a `k`-th order kernel on `[A, B]` yields a `k`-th order kernel on
`[-B, -A]`. -/
theorem neg {k : ℕ} {A B : ℝ} {G : ℝ → ℝ} (hG : IsOrderKernel k A B G) :
    IsOrderKernel k (-B) (-A) (fun u ↦ G (-u)) := by
  refine (isOrderKernel_iff _ _ _ _).mpr ⟨hG.isCompactKernel.neg, fun j hj ↦ ?_⟩
  have hmem := Finset.mem_Icc.mp hj
  have hcomp : ∫ u : ℝ, u ^ j * G (-u) = (-1 : ℝ) ^ j * ∫ u : ℝ, u ^ j * G u := by
    have heq : (fun u : ℝ ↦ u ^ j * G (-u)) = fun u : ℝ ↦ (-1 : ℝ) ^ j * ((-u) ^ j * G (-u)) := by
      ext u
      rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg]
    rw [heq, integral_const_mul]
    congr 1
    have hAB : A ≤ B := (hG.isCompactKernel.A_neg.trans hG.isCompactKernel.B_pos).le
    have hBA : -B ≤ -A := neg_le_neg hAB
    have hsupp1 : ∀ u, u ∉ Icc (-B) (-A) → (-u) ^ j * G (-u) = 0 := fun u hu ↦ by
      have hnot : -u ∉ Icc A B := fun hm ↦ hu ⟨neg_le.mp hm.2, le_neg.mp hm.1⟩
      rw [hG.isCompactKernel.eq_zero_of_notMem_Icc hnot, mul_zero]
    have hsupp2 : ∀ u, u ∉ Icc A B → u ^ j * G u = 0 := fun u hu ↦ by
      rw [hG.isCompactKernel.eq_zero_of_notMem_Icc hu, mul_zero]
    have hcomp_neg :
        ∫ u in (-B)..(-A), (-u) ^ j * G (-u) = ∫ u in A..B, u ^ j * G u := by
      simpa only [neg_neg] using intervalIntegral.integral_comp_neg (a := -B) (b := -A)
        (f := fun u : ℝ ↦ u ^ j * G u)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp1,
      ← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hBA,
      hcomp_neg, intervalIntegral.integral_of_le hAB, Measure.restrict_congr_set Ioc_ae_eq_Icc,
      setIntegral_eq_integral_of_forall_compl_eq_zero hsupp2]
  rw [hcomp, hG.integral_pow_mul_eq_zero hmem.1 hmem.2, mul_zero]

end IsOrderKernel

/-- For every order `k : ℕ`, there exists a bounded measurable kernel `G` supported in `[-1, 1]`
satisfying both `(A₂)` (`∫ -1..1, G = 1`) and `(A₃)` (`∫ u, u ^ j * G u = 0` for `1 ≤ j ≤ k`). -/
theorem exists_isOrderKernel (k : ℕ) : ∃ G : ℝ → ℝ, IsOrderKernel k (-1) 1 G := by
  classical
  let N : ℝ := 2 * (k : ℝ) + 3
  have hN_pos : 0 < N := by positivity
  let a : Fin (k + 1) → ℝ := fun i ↦ (2 * (i : ℝ) + 1) / N
  let b : Fin (k + 1) → ℝ := fun i ↦ (2 * (i : ℝ) + 2) / N
  have ha_lt_hb (i : Fin (k + 1)) : a i < b i := by
    dsimp only [a, b]
    exact div_lt_div_of_pos_right (by linarith) hN_pos
  have ha_nonneg (i : Fin (k + 1)) : 0 ≤ a i := by
    dsimp only [a]
    positivity
  have hb_le_one (i : Fin (k + 1)) : b i ≤ 1 := by
    dsimp only [b, N]
    rw [div_le_one hN_pos]
    have hi : (i : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    linarith
  have hab_sub (i : Fin (k + 1)) : Icc (a i) (b i) ⊆ Icc (-1) 1 := fun u hu ↦
    ⟨by linarith [ha_nonneg i, hu.1], hu.2.trans (hb_le_one i)⟩
  have hdisj : ∀ i i' : Fin (k + 1), i ≠ i' → Disjoint (Icc (a i) (b i)) (Icc (a i') (b i')) := by
    intro i i' hne
    rw [Set.disjoint_left]
    intro u hu hu'
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hij | hij
    · have hlt : b i < a i' := by
        dsimp only [b, a]
        refine div_lt_div_of_pos_right ?_ hN_pos
        have hij' : (i : ℝ) + 1 ≤ (i' : ℝ) := by exact_mod_cast hij
        linarith
      linarith [hu.2, hu'.1]
    · have hlt : b i' < a i := by
        dsimp only [b, a]
        refine div_lt_div_of_pos_right ?_ hN_pos
        have hij' : (i' : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hij
        linarith
      linarith [hu.1, hu'.2]
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    fun j i ↦ ∫ u in a i..b i, u ^ (j : ℕ)
  have hM_det : M.det ≠ 0 := by
    intro hdet
    have hdetT : M.transpose.det = 0 := by simpa [Matrix.det_transpose] using hdet
    obtain ⟨v, hv_ne, hv_mul⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdetT
    let P : Polynomial ℝ := ∑ j : Fin (k + 1), Polynomial.C (v j) * Polynomial.X ^ (j : ℕ)
    have hP_ne : P ≠ 0 := by
      intro hP0
      apply hv_ne
      ext j
      have hcoeff : P.coeff (j : ℕ) = 0 := by rw [hP0, Polynomial.coeff_zero]
      simp only [P, Polynomial.finsetSum_coeff] at hcoeff
      have hsingle : (∑ m : Fin (k + 1),
          (Polynomial.C (v m) * Polynomial.X ^ (m : ℕ)).coeff (j : ℕ)) = v j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro m _ hm
          have hne' : (m : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hm
          simp [hne'.symm]
        · intro hj_mem; exact absurd (Finset.mem_univ j) hj_mem
      rw [hsingle] at hcoeff
      exact hcoeff
    have hP_deg : P.natDegree ≤ k := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le k, fun j _ ↦ ?_⟩
      exact (Polynomial.natDegree_C_mul_X_pow_le (v j) (j : ℕ)).trans
        (Nat.lt_succ_iff.mp j.isLt)
    have hroot : ∀ i : Fin (k + 1), ∃ r ∈ Icc (a i) (b i), P.IsRoot r := by
      intro i
      have hint0 : ∫ u in a i..b i, P.eval u = 0 := by
        have hpeq :
            (fun u : ℝ ↦ P.eval u) = fun u : ℝ ↦ ∑ j : Fin (k + 1), v j * u ^ (j : ℕ) := by
          ext u
          simp [P, Polynomial.eval_finsetSum]
        rw [hpeq, intervalIntegral.integral_finsetSum (f := fun j u ↦ v j * u ^ (j : ℕ))
          fun j _ ↦ (continuous_const.mul (continuous_pow (j : ℕ))).intervalIntegrable _ _]
        have hsum_eq :
            ∑ j : Fin (k + 1), ∫ u in a i..b i, v j * u ^ (j : ℕ) = (M.transpose *ᵥ v) i := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
            intervalIntegral.integral_const_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [M]
          ring
        rw [hsum_eq, hv_mul, Pi.zero_apply]
      by_contra hno
      push Not at hno
      have hsign : (∀ u ∈ Icc (a i) (b i), 0 < P.eval u) ∨
          (∀ u ∈ Icc (a i) (b i), 0 < -P.eval u) := by
        have hnot0 : P.eval (a i) ≠ 0 := hno (a i) (left_mem_Icc.mpr (ha_lt_hb i).le)
        rcases lt_or_gt_of_ne hnot0 with hneg | hpos
        · right
          intro u hu
          by_contra hu_ge
          have hu_le : 0 ≤ P.eval u := by linarith
          obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hu.1 P.continuous.continuousOn
            ⟨hneg.le, hu_le⟩
          exact hno r ⟨hr_mem.1, hr_mem.2.trans hu.2⟩ hr_eq
        · left
          intro u hu
          by_contra hu_le
          have hu_neg : P.eval u ≤ 0 := by linarith
          obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' hu.1 P.continuous.continuousOn
            ⟨hu_neg, hpos.le⟩
          exact hno r ⟨hr_mem.1, hr_mem.2.trans hu.2⟩ hr_eq
      rcases hsign with hpos | hneg
      · have hgt := intervalIntegral.intervalIntegral_pos_of_pos_on
          (P.continuous.intervalIntegrable _ _) (fun u hu ↦ hpos u (Ioo_subset_Icc_self hu))
          (ha_lt_hb i)
        linarith
      · have hgt := intervalIntegral.intervalIntegral_pos_of_pos_on
          (P.continuous.neg.intervalIntegrable _ _) (fun u hu ↦ hneg u (Ioo_subset_Icc_self hu))
          (ha_lt_hb i)
        have hneg_int :
            (∫ u in a i..b i, (-fun x ↦ P.eval x) u) = -∫ u in a i..b i, P.eval u := by
          simp
        rw [hneg_int, hint0, neg_zero] at hgt
        exact lt_irrefl 0 hgt
    choose r hr_mem hr_root using hroot
    have hinj : Function.Injective r := by
      intro i i' hii'
      by_contra hne
      exact Set.disjoint_left.mp (hdisj i i' hne) (hr_mem i) (hii' ▸ hr_mem i')
    let R : Finset ℝ := Finset.univ.image r
    have hR_card : R.card = k + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hR_sub : ∀ x ∈ R, x ∈ P.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact hr_root i
    have hcard_le : R.card ≤ P.natDegree :=
      (Finset.card_le_card hR_sub).trans
        ((Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P))
    omega
  let c : Fin (k + 1) → ℝ := M⁻¹ *ᵥ Pi.single 0 1
  have hMc : M *ᵥ c = Pi.single 0 1 := by
    dsimp only [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM_det),
      Matrix.one_mulVec]
  let G : ℝ → ℝ := fun u ↦ ∑ i : Fin (k + 1), c i * (Icc (a i) (b i)).indicator (fun _ ↦ 1) u
  have hG_supp : Function.support G ⊆ Icc (-1) 1 := by
    intro u hu
    by_contra hu_not
    apply hu
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hni : u ∉ Icc (a i) (b i) := fun hm ↦ hu_not (hab_sub i hm)
    rw [Set.indicator_of_notMem hni, mul_zero]
  have hG_meas : Measurable G := Finset.measurable_sum _ fun i _ ↦
    measurable_const.mul (measurable_const.indicator measurableSet_Icc)
  have hG_bdd : ∃ B₀, ∀ u : ℝ, |G u| ≤ B₀ := by
    refine ⟨∑ i : Fin (k + 1), |c i|, fun u ↦ ?_⟩
    calc |∑ i : Fin (k + 1), c i * (Icc (a i) (b i)).indicator (fun _ ↦ 1) u|
        ≤ ∑ i : Fin (k + 1), |c i * (Icc (a i) (b i)).indicator (fun _ ↦ 1) u| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (k + 1), |c i| := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          by_cases hm : u ∈ Icc (a i) (b i)
          · simp [hm]
          · simp [hm, abs_nonneg]
  have hG_moment (j : ℕ) (hj : j ≤ k) :
      ∫ u : ℝ, u ^ j * G u = (M *ᵥ c) ⟨j, Nat.lt_succ_of_le hj⟩ := by
    have hterm_int (i : Fin (k + 1)) :
        Integrable (fun u : ℝ ↦ c i * ((Icc (a i) (b i)).indicator (fun u ↦ u ^ j) u)) volume := by
      have hfin : volume (Icc (a i) (b i)) ≠ ⊤ := measure_Icc_lt_top.ne
      have hcont : ContinuousOn (fun u : ℝ ↦ u ^ j) (Icc (a i) (b i)) :=
        (continuous_pow j).continuousOn
      exact ((hcont.integrableOn_Icc).integrable_indicator measurableSet_Icc).const_mul (c i)
    have hfun_eq :
        (fun u : ℝ ↦ u ^ j * G u) =
          fun u : ℝ ↦ ∑ i : Fin (k + 1), c i * ((Icc (a i) (b i)).indicator (fun u ↦ u ^ j) u) := by
      ext u
      simp only [G, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hm : u ∈ Icc (a i) (b i) <;> simp [hm, mul_comm]
    rw [hfun_eq]
    change ∫ u : ℝ, ∑ i : Fin (k + 1),
        (fun i u ↦ c i * ((Icc (a i) (b i)).indicator (fun u ↦ u ^ j) u)) i u =
      (M *ᵥ c) ⟨j, Nat.lt_succ_of_le hj⟩
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ hterm_int i]
    have hsum_eq :
        (∑ i : Fin (k + 1), ∫ u : ℝ, c i * ((Icc (a i) (b i)).indicator (fun u ↦ u ^ j) u)) =
          ∑ i : Fin (k + 1), M ⟨j, Nat.lt_succ_of_le hj⟩ i * c i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul, integral_indicator measurableSet_Icc,
        ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le (ha_lt_hb i).le]
      dsimp only [M]
      ring
    simpa only [Matrix.mulVec, dotProduct] using hsum_eq
  have hG_Icc : ∫ u in (-1 : ℝ)..1, G u = 1 := by
    have hsupp_0 : ∀ u, u ∉ Set.Icc (-1 : ℝ) 1 → G u = 0 := fun u hu ↦
      Function.notMem_support.mp fun hs ↦ hu (hG_supp hs)
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      Measure.restrict_congr_set Ioc_ae_eq_Icc,
      setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_0]
    have hm0 := hG_moment 0 (Nat.zero_le k)
    simp only [pow_zero, one_mul] at hm0
    rw [hm0, hMc]
    simp
  refine ⟨G, (isOrderKernel_iff k (-1) 1 G).mpr
    ⟨(isCompactKernel_iff (-1) 1 G).mpr
      ⟨by norm_num, by norm_num, hG_meas, hG_bdd, hG_supp, hG_Icc⟩,
     fun j hj ↦ ?_⟩⟩
  have hmem := Finset.mem_Icc.mp hj
  rw [hG_moment j hmem.2, hMc]
  have hne0 : (⟨j, Nat.lt_succ_of_le hmem.2⟩ : Fin (k + 1)) ≠ 0 := by
    intro heq
    have h0 : j = 0 := congrArg Fin.val heq
    linarith [hmem.1]
  simp [hne0]

/-! ### Affine kernel change-of-variables and `timeMeasure` embedding -/

/-- Support of `τ ↦ G ((τ - t) / φ)` lies in `[t + φ * A, t + φ * B]` for `0 < φ`. -/
theorem support_kernel_affine_subset {A B t φ : ℝ} {G : ℝ → ℝ} (hG : IsCompactKernel A B G)
    (hφ : 0 < φ) :
    Function.support (fun τ : ℝ ↦ G ((τ - t) / φ)) ⊆ Icc (t + φ * A) (t + φ * B) := by
  intro τ hτ
  have hmem : (τ - t) / φ ∈ Icc A B := hG.support_subset hτ
  refine ⟨?_, ?_⟩
  · have := (le_div_iff₀ hφ).mp hmem.1
    linarith
  · have := (div_le_iff₀ hφ).mp hmem.2
    linarith

/-- Exact affine change of variables for compactly supported kernels on `[0, T]`:
`φ⁻¹ * ∫ τ in 0..T, G ((τ - t) / φ) * f τ = ∫ u : ℝ, G u * f (t + φ * u)`. -/
theorem intervalIntegral_kernel_mul_eq {A B T t φ : ℝ} {G f : ℝ → ℝ}
    (hG : IsCompactKernel A B G) (hφ : 0 < φ) (hlo : 0 ≤ t + φ * A) (hhi : t + φ * B ≤ T) :
    φ⁻¹ * ∫ τ in (0 : ℝ)..T, G ((τ - t) / φ) * f τ = ∫ u : ℝ, G u * f (t + φ * u) := by
  have hcongr1 : (fun τ : ℝ ↦ G ((τ - t) / φ) * f τ) =
      fun τ : ℝ ↦ (fun y : ℝ ↦ G (y / φ) * f (t + y)) (τ - t) := by
    ext τ
    dsimp only
    rw [add_sub_cancel]
  have hcongr2 : (fun y : ℝ ↦ G (y / φ) * f (t + y)) =
      fun y : ℝ ↦ (fun u : ℝ ↦ G u * f (t + φ * u)) (y / φ) := by
    ext y
    dsimp only
    rw [mul_div_cancel₀ _ hφ.ne']
  rw [hcongr1, intervalIntegral.integral_comp_sub_right (fun y : ℝ ↦ G (y / φ) * f (t + y)) t,
    hcongr2, intervalIntegral.integral_comp_div (fun u : ℝ ↦ G u * f (t + φ * u)) hφ.ne',
    smul_eq_mul, inv_mul_cancel_left₀ hφ.ne']
  have hle : (0 - t) / φ ≤ (T - t) / φ := by
    refine div_le_div_of_nonneg_right ?_ hφ.le
    linarith [show t + φ * A ≤ t + φ * B by nlinarith [hG.A_neg, hG.B_pos]]
  have hIcc_sub : Icc A B ⊆ Icc ((0 - t) / φ) ((T - t) / φ) := fun u hu ↦
    ⟨(div_le_iff₀ hφ).mpr (by
        have hmul : φ * A ≤ φ * u := mul_le_mul_of_nonneg_left hu.1 hφ.le
        linarith),
     (le_div_iff₀ hφ).mpr (by
        have hmul : φ * u ≤ φ * B := mul_le_mul_of_nonneg_left hu.2 hφ.le
        linarith)⟩
  have hsupp : ∀ u, u ∉ Icc ((0 - t) / φ) ((T - t) / φ) → G u * f (t + φ * u) = 0 := fun u hu ↦ by
    have hnot : u ∉ Icc A B := fun hm ↦ hu (hIcc_sub hm)
    rw [hG.eq_zero_of_notMem_Icc hnot, zero_mul]
  rw [intervalIntegral.integral_of_le hle, Measure.restrict_congr_set Ioc_ae_eq_Icc,
    setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]

/-- Scaled identity `∫ τ in 0..T, G ((τ - t) / φ) * f τ = φ * ∫ u : ℝ, G u * f (t + φ * u)`. -/
theorem integral_kernel_mul_eq {A B T t φ : ℝ} {G f : ℝ → ℝ}
    (hG : IsCompactKernel A B G) (hφ : 0 < φ) (hlo : 0 ≤ t + φ * A) (hhi : t + φ * B ≤ T) :
    ∫ τ in (0 : ℝ)..T, G ((τ - t) / φ) * f τ = φ * ∫ u : ℝ, G u * f (t + φ * u) := by
  have h := intervalIntegral_kernel_mul_eq (f := f) hG hφ hlo hhi
  calc ∫ τ in (0 : ℝ)..T, G ((τ - t) / φ) * f τ
      = φ * (φ⁻¹ * ∫ τ in (0 : ℝ)..T, G ((τ - t) / φ) * f τ) := by
        rw [← mul_assoc, mul_inv_cancel₀ hφ.ne', one_mul]
    _ = φ * ∫ u : ℝ, G u * f (t + φ * u) := by rw [h]

/-- Exact affine change of variables for the reversed-argument kernel `G ((t - s) / φ)` on
`[0, T]`:
`φ⁻¹ * ∫ s in 0..T, G ((t - s) / φ) * f s = ∫ u : ℝ, G u * f (t - φ * u)`. -/
theorem integral_revKernel_mul_eq {A B T t φ : ℝ} {G f : ℝ → ℝ}
    (hG : IsCompactKernel A B G) (hφ : 0 < φ) (hlo : 0 ≤ t - φ * B) (hhi : t - φ * A ≤ T) :
    φ⁻¹ * ∫ s in (0 : ℝ)..T, G ((t - s) / φ) * f s = ∫ u : ℝ, G u * f (t - φ * u) := by
  have hGneg := hG.neg
  have hcongr : (fun s : ℝ ↦ G ((t - s) / φ) * f s) =
      fun s : ℝ ↦ G (-((s - t) / φ)) * f s := by
    ext s
    rw [show -((s - t) / φ) = (t - s) / φ by ring]
  rw [hcongr, intervalIntegral_kernel_mul_eq (f := f) hGneg hφ
    (by linarith : 0 ≤ t + φ * (-B)) (by linarith : t + φ * (-A) ≤ T)]
  have hsupp_neg : ∀ u, u ∉ Icc (-B) (-A) → G (-u) * f (t + φ * u) = 0 := fun u hu ↦ by
    rw [hGneg.eq_zero_of_notMem_Icc hu, zero_mul]
  have hsupp_pos : ∀ u, u ∉ Icc A B → G u * f (t - φ * u) = 0 := fun u hu ↦ by
    rw [hG.eq_zero_of_notMem_Icc hu, zero_mul]
  have hle1 : -B ≤ -A := neg_le_neg (hG.A_neg.trans hG.B_pos).le
  have hle2 : A ≤ B := (hG.A_neg.trans hG.B_pos).le
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_neg,
    ← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hle1]
  have hcomp :
      ∫ u in (-B)..(-A), G (-u) * f (t + φ * u) = ∫ u in A..B, G u * f (t - φ * u) := by
    have hcomp' := intervalIntegral.integral_comp_neg (a := -B) (b := -A)
      (f := fun u : ℝ ↦ G u * f (t - φ * u))
    simpa only [neg_neg, mul_neg, sub_neg_eq_add] using hcomp'
  rw [hcomp, intervalIntegral.integral_of_le hle2, Measure.restrict_congr_set Ioc_ae_eq_Icc,
    setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_pos]

/-- `MemLp` membership in `timeMeasure T.toNNReal` for any bounded measurable kernel
`τ ↦ G ((τ - t) / φ)`. -/
theorem memLp_timeMeasure_kernel {A B T t φ : ℝ} {G : ℝ → ℝ} (hG : IsCompactKernel A B G) :
    MemLp (fun s : ℝ≥0 ↦ G ((s - t) / φ)) 2 (timeMeasure T.toNNReal) := by
  rw [IsBifractionalBrownianMotion.memLp_timeMeasure_iff_memLp_Ioc T.toNNReal
    (fun τ : ℝ ↦ G ((τ - t) / φ))]
  obtain ⟨MG, hMG⟩ := hG.exists_bound
  have hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T.toNNReal)) := ⟨by simp⟩
  have hmeas : AEStronglyMeasurable (fun τ : ℝ ↦ G ((τ - t) / φ))
      (volume.restrict (Ioc (0 : ℝ) T.toNNReal)) :=
    (hG.measurable.comp ((measurable_id.sub_const t).div_const φ)).aestronglyMeasurable
  exact MemLp.of_bound hmeas MG (.of_forall fun τ ↦ by simpa [Real.norm_eq_abs] using hMG _)

/-- `MemLp` membership in `timeMeasure T.toNNReal` for the reversed-argument kernel
`s ↦ G ((t - s) / φ)`. -/
theorem memLp_timeMeasure_revKernel {A B T t φ : ℝ} {G : ℝ → ℝ} (hG : IsCompactKernel A B G) :
    MemLp (fun s : ℝ≥0 ↦ G ((t - s) / φ)) 2 (timeMeasure T.toNNReal) := by
  have hcongr : (fun s : ℝ≥0 ↦ G ((t - s) / φ)) = fun s : ℝ≥0 ↦ G (-((s - t) / φ)) := by
    ext s; rw [show -(((s : ℝ) - t) / φ) = (t - (s : ℝ)) / φ by ring]
  rw [hcongr]
  exact memLp_timeMeasure_kernel hG.neg

/-! ### Exact regular-plus-singular variance decomposition and bounds -/

private lemma bifbmTimeRep_toTimeLp_ae_eq {T : ℝ≥0} {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg : MemLp (fun s : ℝ≥0 ↦ g s) 2 (timeMeasure T)) :
    (fun u : ℝ ↦ IsBifractionalBrownianMotion.bifbmTimeRep T (toTimeLp T g) u) =ᵐ[
      volume.restrict (Ioc (0 : ℝ) T)] g := by
  have hmap : (timeMeasure T).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc (0 : ℝ) T) := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply NNReal.continuous_coe.measurable hs,
      timeMeasure_apply T (NNReal.continuous_coe.measurable hs), Measure.restrict_apply hs]
    congr 1
    ext x
    constructor
    · rintro ⟨y, ⟨hy_pre, hy_mem⟩, rfl⟩
      exact ⟨hy_pre, ⟨NNReal.coe_pos.mpr hy_mem.1, hy_mem.2⟩⟩
    · rintro ⟨hx_s, hx_0, hx_T⟩
      exact ⟨x.toNNReal, ⟨by simpa [Real.coe_toNNReal x hx_0.le] using hx_s,
        Real.toNNReal_pos.mpr hx_0, Real.toNNReal_le_iff_le_coe.mpr hx_T⟩,
        Real.coe_toNNReal x hx_0.le⟩
  have hm_rep : Measurable (IsBifractionalBrownianMotion.bifbmTimeRep T (toTimeLp T g)) :=
    Measurable.ite measurableSet_Ici
      ((Lp.stronglyMeasurable (toTimeLp T g)).measurable.comp continuous_real_toNNReal.measurable)
      measurable_const
  change ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) T),
    IsBifractionalBrownianMotion.bifbmTimeRep T (toTimeLp T g) u = g u
  rw [← hmap, ae_map_iff NNReal.continuous_coe.measurable.aemeasurable
    (measurableSet_eq_fun hm_rep hg_meas)]
  filter_upwards [coeFn_toTimeLp_of_memLp hg] with s hs
  simpa only [Set.mem_ofPred_eq, IsBifractionalBrownianMotion.bifbmTimeRep_coe] using hs

private noncomputable def bifbmRegKernelVal (H K u v : ℝ) : ℝ :=
  if u = v then 0
  else bifbmKernelAlpha H K * (u ^ (2 * H) + v ^ (2 * H)) ^ (K - 2) * (u * v) ^ (2 * H - 1)

private lemma measurable_bifbmRegKernelVal (H K : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ bifbmRegKernelVal H K p.1 p.2) := by
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const ?_
  have h1 : Measurable (fun p : ℝ × ℝ ↦
      ((p.1 ^ (2 * H) + p.2 ^ (2 * H)) ^ (K - 2))) :=
    ((measurable_fst.pow_const _).add (measurable_snd.pow_const _)).pow_const _
  have h2 : Measurable (fun p : ℝ × ℝ ↦ (p.1 * p.2) ^ (2 * H - 1)) :=
    (measurable_fst.mul measurable_snd).pow_const _
  exact (measurable_const.mul h1).mul h2

private lemma regInt_kernel_integrable_and_bound {H K A B r T : ℝ} {G : ℝ → ℝ}
    (hH : 0 ≤ H) (hK1 : K ≤ 1) (hr : 0 < r) (hG : IsCompactKernel A B G) :
    ∃ C > 0, ∀ {t φ : ℝ}, 0 < φ → r ≤ t + φ * A → t + φ * B ≤ T →
      Integrable (fun p : ℝ × ℝ ↦
        G p.1 * G p.2 * bifbmRegKernelVal H K (t + φ * p.1) (t + φ * p.2)) volume ∧
      |∫ p : ℝ × ℝ, G p.1 * G p.2 * bifbmRegKernelVal H K (t + φ * p.1) (t + φ * p.2)| ≤ C := by
  obtain ⟨MG, hMG⟩ := hG.exists_bound
  have hMG0 : 0 ≤ MG := (abs_nonneg _).trans (hMG 0)
  have hAB : A ≤ B := (hG.A_neg.trans hG.B_pos).le
  let Creg : ℝ := |bifbmKernelAlpha H K| * (2 * r ^ (2 * H)) ^ (K - 2) *
    max ((r ^ 2) ^ (2 * H - 1)) ((max T r ^ 2) ^ (2 * H - 1))
  have hCreg0 : 0 ≤ Creg := by positivity
  refine ⟨(B - A) ^ 2 * (MG * MG * Creg) + 1, by positivity, fun {t φ} hφ hlo hhi ↦ ?_⟩
  have hT_ge : r ≤ T := by nlinarith [hG.A_neg, hG.B_pos]
  have hT : 0 ≤ T := hr.le.trans hT_ge
  have hmaxT : max T r = T := max_eq_left hT_ge
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      G p.1 * G p.2 * bifbmRegKernelVal H K (t + φ * p.1) (t + φ * p.2)) volume := by
    refine ((hG.measurable.comp measurable_fst).mul
      (hG.measurable.comp measurable_snd)).mul ?_ |>.aestronglyMeasurable
    exact (measurable_bifbmRegKernelVal H K).comp
      ((measurable_const.add (measurable_const.mul measurable_fst)).prodMk
        (measurable_const.add (measurable_const.mul measurable_snd)))
  have hfin : volume ((Icc A B) ×ˢ (Icc A B)) ≠ ⊤ := by
    rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne
  have hdom : Integrable (fun p : ℝ × ℝ ↦
      ((Icc A B) ×ˢ (Icc A B)).indicator (fun _ ↦ MG * MG * Creg) p) volume :=
    (integrableOn_const hfin (C := MG * MG * Creg)).integrable_indicator
      (measurableSet_Icc.prod measurableSet_Icc)
  have hnorm_le : ∀ p : ℝ × ℝ,
      ‖G p.1 * G p.2 * bifbmRegKernelVal H K (t + φ * p.1) (t + φ * p.2)‖ ≤
        ((Icc A B) ×ˢ (Icc A B)).indicator (fun _ ↦ MG * MG * Creg) p := by
    intro p
    rw [Real.norm_eq_abs]
    by_cases hp : p ∈ (Icc A B) ×ˢ (Icc A B)
    · rw [Set.indicator_of_mem hp]
      have hu_lo : r ≤ t + φ * p.1 := hlo.trans (by nlinarith [hp.1.1])
      have hu_hi : t + φ * p.1 ≤ T := by nlinarith [hp.1.2, hhi]
      have hv_lo : r ≤ t + φ * p.2 := hlo.trans (by nlinarith [hp.2.1])
      have hv_hi : t + φ * p.2 ≤ T := by nlinarith [hp.2.2, hhi]
      have hu_pos : 0 < t + φ * p.1 := lt_of_lt_of_le hr hu_lo
      have hv_pos : 0 < t + φ * p.2 := lt_of_lt_of_le hr hv_lo
      have hreg_le : |bifbmRegKernelVal H K (t + φ * p.1) (t + φ * p.2)| ≤ Creg := by
        dsimp only [bifbmRegKernelVal]
        split_ifs
        · simpa only [abs_zero] using hCreg0
        · have hsum_ge : 2 * r ^ (2 * H) ≤
              (t + φ * p.1) ^ (2 * H) + (t + φ * p.2) ^ (2 * H) := by
            have h1 := Real.rpow_le_rpow hr.le hu_lo (by positivity : 0 ≤ 2 * H)
            have h2 := Real.rpow_le_rpow hr.le hv_lo (by positivity : 0 ≤ 2 * H)
            linarith
          have hk2 : K - 2 ≤ 0 := by linarith
          have hpow1 : ((t + φ * p.1) ^ (2 * H) + (t + φ * p.2) ^ (2 * H)) ^ (K - 2) ≤
              (2 * r ^ (2 * H)) ^ (K - 2) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hsum_ge hk2
          have hprod_lo : r ^ 2 ≤ (t + φ * p.1) * (t + φ * p.2) := by
            rw [sq]; exact mul_le_mul hu_lo hv_lo hr.le hu_pos.le
          have hprod_hi : (t + φ * p.1) * (t + φ * p.2) ≤ max T r ^ 2 := by
            rw [hmaxT, sq]; exact mul_le_mul hu_hi hv_hi hv_pos.le hT
          have hpow2 : ((t + φ * p.1) * (t + φ * p.2)) ^ (2 * H - 1) ≤
              max ((r ^ 2) ^ (2 * H - 1)) ((max T r ^ 2) ^ (2 * H - 1)) := by
            rcases le_or_gt 0 (2 * H - 1) with hexp | hexp
            · exact (Real.rpow_le_rpow (mul_pos hu_pos hv_pos).le hprod_hi hexp).trans
                (le_max_right _ _)
            · exact (Real.rpow_le_rpow_of_nonpos (by positivity) hprod_lo hexp.le).trans
                (le_max_left _ _)
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
            abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hpow1 (abs_nonneg _)) hpow2
            (Real.rpow_nonneg (by positivity) _) (by positivity)
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hMG p.1) (hMG p.2) (abs_nonneg _) hMG0) hreg_le
        (abs_nonneg _) (mul_nonneg hMG0 hMG0)
    · rw [Set.indicator_of_notMem hp]
      by_cases h1 : p.1 ∈ Icc A B
      · have h2 : p.2 ∉ Icc A B := fun hm2 ↦ hp ⟨h1, hm2⟩
        rw [hG.eq_zero_of_notMem_Icc h2, mul_zero, zero_mul, abs_zero]
      · rw [hG.eq_zero_of_notMem_Icc h1, zero_mul, zero_mul, abs_zero]
  have hint : Integrable (fun p : ℝ × ℝ ↦
      G p.1 * G p.2 * bifbmRegKernelVal H K (t + φ * p.1) (t + φ * p.2)) volume :=
    hdom.mono' hmeas (.of_forall hnorm_le)
  refine ⟨hint, ?_⟩
  have hdom_eval :
      ∫ p : ℝ × ℝ, ((Icc A B) ×ˢ (Icc A B)).indicator (fun _ ↦ MG * MG * Creg) p =
        (B - A) ^ 2 * (MG * MG * Creg) := by
    rw [integral_indicator (measurableSet_Icc.prod measurableSet_Icc), setIntegral_const,
      smul_eq_mul, measureReal_def, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod,
      ENNReal.toReal_mul, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hAB), sq]
  calc |∫ p : ℝ × ℝ, G p.1 * G p.2 * bifbmRegKernelVal H K (t + φ * p.1) (t + φ * p.2)|
      = ‖∫ p : ℝ × ℝ, G p.1 * G p.2 * bifbmRegKernelVal H K (t + φ * p.1) (t + φ * p.2)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ p : ℝ × ℝ, ‖G p.1 * G p.2 * bifbmRegKernelVal H K (t + φ * p.1) (t + φ * p.2)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ p : ℝ × ℝ, ((Icc A B) ×ˢ (Icc A B)).indicator (fun _ ↦ MG * MG * Creg) p :=
        integral_mono hint.norm hdom hnorm_le
    _ = (B - A) ^ 2 * (MG * MG * Creg) := hdom_eval
    _ ≤ (B - A) ^ 2 * (MG * MG * Creg) + 1 := by linarith

/-- Exact regular-plus-singular variance decomposition for the bifractional Wiener integral of
a scaled compact kernel `τ ↦ G ((τ - t) / φ)` supported in `(0, T]`:
`Var[I_T(W)(G((· - t)/φ)); P] = φ² * regInt + φ^{2 H K} * singularKernelVar H K G`. -/
theorem variance_wienerIntegralL2_kernel_eq {Ω : Type*} [MeasurableSpace Ω]
    {H K A B T t φ : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {G : ℝ → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (hT : 0 ≤ T) (hG : IsCompactKernel A B G) (hφ : 0 < φ)
    (hlo : 0 < t + φ * A) (hhi : t + φ * B ≤ T)
    (hW : IsBifractionalBrownianMotion H K W P) :
    let g : ℝ → ℝ := fun τ ↦ G ((τ - t) / φ)
    let regInt : ℝ :=
      ∫ p : ℝ × ℝ, G p.1 * G p.2 *
        (bifbmKernelAlpha H K *
          ((t + φ * p.1) ^ (2 * H) + (t + φ * p.2) ^ (2 * H)) ^ (K - 2) *
          ((t + φ * p.1) * (t + φ * p.2)) ^ (2 * H - 1))
    Var[hW.wienerIntegralL2 T.toNNReal (toTimeLp T.toNNReal g); P] =
      φ ^ 2 * regInt + φ ^ (2 * H * K) * singularKernelVar H K G := by
  intro g regInt
  have := hW.isProbabilityMeasure
  have hg_meas : Measurable g :=
    hG.measurable.comp ((measurable_id.sub_const t).div_const φ)
  have hg_mem_time : MemLp (fun s : ℝ≥0 ↦ g s) 2 (timeMeasure T.toNNReal) :=
    memLp_timeMeasure_kernel hG
  have hg_mem_Ioc : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) T)) := by
    simpa only [Real.coe_toNNReal T hT] using
      (IsBifractionalBrownianMotion.memLp_timeMeasure_iff_memLp_Ioc T.toNNReal g).mp hg_mem_time
  have hvar := hW.variance_wienerIntegralL2 hH0 hK0 hK1 hHK T.toNNReal
    (toTimeLp T.toNNReal g)
  rw [Real.coe_toNNReal T hT] at hvar
  have hae_rep :
      (fun u : ℝ ↦
        IsBifractionalBrownianMotion.bifbmTimeRep T.toNNReal (toTimeLp T.toNNReal g) u) =ᵐ[
          volume.restrict (Ioc (0 : ℝ) T)] g := by
    simpa only [Real.coe_toNNReal T hT] using
      bifbmTimeRep_toTimeLp_ae_eq hg_meas hg_mem_time
  let μT := volume.restrict (Ioc (0 : ℝ) T)
  have hprod_ae :
      (fun p : ℝ × ℝ ↦
          IsBifractionalBrownianMotion.bifbmTimeRep T.toNNReal (toTimeLp T.toNNReal g) p.1 *
            IsBifractionalBrownianMotion.bifbmTimeRep T.toNNReal (toTimeLp T.toNNReal g) p.2 *
            bifbmSecondDerivKernel H K p.1 p.2) =ᵐ[μT.prod μT]
        fun p : ℝ × ℝ ↦ g p.1 * g p.2 * bifbmSecondDerivKernel H K p.1 p.2 := by
    have hae1 : (fun p : ℝ × ℝ ↦
        IsBifractionalBrownianMotion.bifbmTimeRep T.toNNReal (toTimeLp T.toNNReal g) p.1) =ᵐ[
          μT.prod μT] fun p : ℝ × ℝ ↦ g p.1 :=
      Measure.quasiMeasurePreserving_fst.ae_eq_comp hae_rep
    have hae2 : (fun p : ℝ × ℝ ↦
        IsBifractionalBrownianMotion.bifbmTimeRep T.toNNReal (toTimeLp T.toNNReal g) p.2) =ᵐ[
          μT.prod μT] fun p : ℝ × ℝ ↦ g p.2 :=
      Measure.quasiMeasurePreserving_snd.ae_eq_comp hae_rep
    filter_upwards [hae1, hae2] with p h1 h2
    rw [h1, h2]
  have hvar_g :
      Var[hW.wienerIntegralL2 T.toNNReal (toTimeLp T.toNNReal g); P] =
        ∫ p in (Ioc (0 : ℝ) T) ×ˢ (Ioc (0 : ℝ) T),
          g p.1 * g p.2 * bifbmSecondDerivKernel H K p.1 p.2 := by
    rw [hvar, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    exact integral_congr_ae hprod_ae
  have hg_supp_Ioc : Function.support g ⊆ Ioc 0 T := fun τ hτ ↦ by
    have hm := support_kernel_affine_subset hG hφ hτ
    exact ⟨lt_of_lt_of_le hlo hm.1, hm.2.trans hhi⟩
  have hcompl_zero : ∀ p : ℝ × ℝ, p ∉ (Ioc (0 : ℝ) T) ×ˢ (Ioc (0 : ℝ) T) →
      g p.1 * g p.2 * bifbmSecondDerivKernel H K p.1 p.2 = 0 := fun p hp ↦ by
    by_cases h1 : p.1 ∈ Ioc (0 : ℝ) T
    · have h2 : p.2 ∉ Ioc (0 : ℝ) T := fun hm2 ↦ hp ⟨h1, hm2⟩
      have hg2 : g p.2 = 0 := Function.notMem_support.mp fun hs ↦ h2 (hg_supp_Ioc hs)
      rw [hg2, mul_zero, zero_mul]
    · have hg1 : g p.1 = 0 := Function.notMem_support.mp fun hs ↦ h1 (hg_supp_Ioc hs)
      rw [hg1, zero_mul, zero_mul]
  have hint_prod_T :
      IntegrableOn (fun p : ℝ × ℝ ↦ g p.1 * g p.2 * bifbmSecondDerivKernel H K p.1 p.2)
        ((Ioc (0 : ℝ) T) ×ˢ (Ioc (0 : ℝ) T)) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    exact integrable_mul_bifbmSecondDerivKernel hH0 hK0 hK1 hHK hT hg_mem_Ioc hg_mem_Ioc
  have hint_univ :
      Integrable (fun p : ℝ × ℝ ↦ g p.1 * g p.2 * bifbmSecondDerivKernel H K p.1 p.2) volume :=
    (integrableOn_iff_integrable_of_support_subset fun p hp ↦ by
      by_contra hnot
      exact hp (hcompl_zero p hnot)).mp hint_prod_T
  have hvar_univ :
      Var[hW.wienerIntegralL2 T.toNNReal (toTimeLp T.toNNReal g); P] =
        ∫ p : ℝ × ℝ, g p.1 * g p.2 * bifbmSecondDerivKernel H K p.1 p.2 := by
    rw [hvar_g, setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_zero]
  obtain ⟨_, _, hC⟩ := regInt_kernel_integrable_and_bound hH0.le hK1 hlo hG
  obtain ⟨hreg_int, _⟩ := hC hφ le_rfl hhi
  have hHK1 : H * K < 1 := by nlinarith
  have hsing_int : Integrable (fun p : ℝ × ℝ ↦
      φ ^ (2 * H * K - 2) * (bifbmKernelBeta H K * (G p.1 * G p.2 * |p.1 - p.2| ^ (2 * H * K - 2))))
      volume := by
    simpa only [mul_assoc] using
      ((integrable_prod_mul_abs_sub_rpow hHK hHK1 hG.integrable hG.memLp_two).const_mul
        (bifbmKernelBeta H K)).const_mul (φ ^ (2 * H * K - 2))
  have hsum_int := hreg_int.add hsing_int
  have hae_ne : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ p.2 := by
    simpa only [Measure.volume_eq_prod] using ae_ne_prod_volume (volume : Measure ℝ) volume
  have hae_reg :
      (fun p : ℝ × ℝ ↦ G p.1 * G p.2 * bifbmRegKernelVal H K (t + φ * p.1) (t + φ * p.2)) =ᵐ[
        volume]
      (fun p : ℝ × ℝ ↦ G p.1 * G p.2 *
        (bifbmKernelAlpha H K *
          ((t + φ * p.1) ^ (2 * H) + (t + φ * p.2) ^ (2 * H)) ^ (K - 2) *
          ((t + φ * p.1) * (t + φ * p.2)) ^ (2 * H - 1))) := by
    filter_upwards [hae_ne] with p hne
    have huv : t + φ * p.1 ≠ t + φ * p.2 := fun heq ↦
      hne (mul_left_cancel₀ hφ.ne' (add_left_cancel heq))
    simp only [bifbmRegKernelVal, huv, ↓reduceIte]
  have hae_split :
      (fun p : ℝ × ℝ ↦ G p.1 * G p.2 * bifbmSecondDerivKernel H K (t + φ * p.1) (t + φ * p.2)) =ᵐ[
        volume]
      (fun p : ℝ × ℝ ↦
        G p.1 * G p.2 * bifbmRegKernelVal H K (t + φ * p.1) (t + φ * p.2) +
          φ ^ (2 * H * K - 2) *
            (bifbmKernelBeta H K * (G p.1 * G p.2 * |p.1 - p.2| ^ (2 * H * K - 2)))) := by
    filter_upwards [hae_ne] with p hne
    by_cases hG0 : G p.1 * G p.2 = 0
    · simp [hG0]
    · have hp1 : p.1 ∈ Icc A B := hG.support_subset fun h0 ↦ hG0 (by simp [h0])
      have hp2 : p.2 ∈ Icc A B := hG.support_subset fun h0 ↦ hG0 (by simp [h0])
      have hu_pos : 0 < t + φ * p.1 := lt_of_lt_of_le hlo (by nlinarith [hp1.1])
      have hv_pos : 0 < t + φ * p.2 := lt_of_lt_of_le hlo (by nlinarith [hp2.1])
      have huv : t + φ * p.1 ≠ t + φ * p.2 := fun heq ↦
        hne (mul_left_cancel₀ hφ.ne' (add_left_cancel heq))
      rw [bifbmSecondDerivKernel_of_pos hu_pos hv_pos huv]
      dsimp only [bifbmRegKernelVal]
      simp only [huv, ↓reduceIte]
      have hdiff_abs : |(t + φ * p.1) - (t + φ * p.2)| = φ * |p.1 - p.2| := by
        rw [show (t + φ * p.1) - (t + φ * p.2) = φ * (p.1 - p.2) by ring, abs_mul,
          abs_of_pos hφ]
      rw [hdiff_abs, Real.mul_rpow hφ.le (abs_nonneg _)]
      ring
  have hint_rhs :
      Integrable (fun p : ℝ × ℝ ↦
        G p.1 * G p.2 * bifbmSecondDerivKernel H K (t + φ * p.1) (t + φ * p.2)) volume :=
    hsum_int.congr hae_split.symm
  have hcov :
      ∫ p : ℝ × ℝ, g p.1 * g p.2 * bifbmSecondDerivKernel H K p.1 p.2 =
        φ ^ 2 *
          ∫ p : ℝ × ℝ, G p.1 * G p.2 * bifbmSecondDerivKernel H K (t + φ * p.1) (t + φ * p.2) := by
    have hcov1d (h : ℝ → ℝ) : ∫ τ : ℝ, h τ = φ * ∫ u : ℝ, h (t + φ * u) := by
      have h1 := Measure.integral_comp_mul_left (fun y : ℝ ↦ h (t + y)) φ
      rw [integral_add_left_eq_self h t, smul_eq_mul, abs_of_pos (inv_pos.mpr hφ)] at h1
      rw [h1, ← mul_assoc, mul_inv_cancel₀ hφ.ne', one_mul]
    rw [Measure.volume_eq_prod ℝ ℝ, integral_prod _ hint_univ,
      integral_prod _ (by rwa [← Measure.volume_eq_prod])]
    have hinner :
        (fun τ : ℝ ↦ ∫ τ' : ℝ, g τ * g τ' * bifbmSecondDerivKernel H K τ τ') =
          fun τ : ℝ ↦ φ * ∫ v : ℝ, g τ * G v * bifbmSecondDerivKernel H K τ (t + φ * v) := by
      ext τ
      rw [hcov1d fun τ' : ℝ ↦ g τ * g τ' * bifbmSecondDerivKernel H K τ τ']
      congr 1
      refine integral_congr_ae (.of_forall fun v ↦ ?_)
      have hg_v : g (t + φ * v) = G v := by
        dsimp only [g]
        rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hφ.ne']
      dsimp only
      rw [hg_v]
    rw [hinner, integral_const_mul,
      hcov1d fun τ : ℝ ↦ ∫ v : ℝ, g τ * G v * bifbmSecondDerivKernel H K τ (t + φ * v),
      ← mul_assoc, ← sq]
    congr 1
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    have hg_u : g (t + φ * u) = G u := by
      dsimp only [g]
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hφ.ne']
    dsimp only
    rw [hg_u]
  rw [hvar_univ, hcov, integral_congr_ae hae_split, integral_add hreg_int hsing_int,
    integral_congr_ae hae_reg, integral_const_mul, integral_const_mul, ← singularKernelVar_def]
  rw [mul_add, ← mul_assoc (φ ^ 2),
    show φ ^ 2 * φ ^ (2 * H * K - 2) = φ ^ (2 * H * K) by
      rw [← Real.rpow_natCast φ 2, ← Real.rpow_add hφ]; congr 1; ring]

/-- Symmetry of `singularKernelVar` under kernel argument reflection `u ↦ -u`. -/
theorem singularKernelVar_neg (H K : ℝ) (G : ℝ → ℝ) :
    singularKernelVar H K (fun u ↦ G (-u)) = singularKernelVar H K G := by
  rw [singularKernelVar_def, singularKernelVar_def]
  congr 1
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.neg ℝ)
  have hmp : MeasurePreserving (⇑e) volume volume := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  have heq : (fun p : ℝ × ℝ ↦ G (-p.1) * G (-p.2) * |p.1 - p.2| ^ (2 * H * K - 2)) =
      fun p : ℝ × ℝ ↦ (fun q : ℝ × ℝ ↦ G q.1 * G q.2 * |q.1 - q.2| ^ (2 * H * K - 2)) (e p) := by
    ext p
    change G (-p.1) * G (-p.2) * |p.1 - p.2| ^ (2 * H * K - 2) =
      G (-p.1) * G (-p.2) * |-p.1 - -p.2| ^ (2 * H * K - 2)
    rw [show -p.1 - -p.2 = -(p.1 - p.2) by ring, abs_neg]
  rw [heq]
  exact hmp.integral_comp' (fun q : ℝ × ℝ ↦ G q.1 * G q.2 * |q.1 - q.2| ^ (2 * H * K - 2))

/-- Uniform interior regular-term variance remainder bound for scaled compact kernels:
for `0 < r` and `r ≤ t + φ * A`, `t + φ * B ≤ T`,
`|Var[I_T(W)(G((· - t)/φ)); P] - φ^{2HK} σ²_{H,K}| ≤ C φ²` uniformly in `t`, `φ`, `W`, `P`. -/
theorem abs_variance_wienerIntegralL2_kernel_sub_le {H K A B r T : ℝ} {G : ℝ → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (hr : 0 < r) (hG : IsCompactKernel A B G) :
    ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
      (hW : IsBifractionalBrownianMotion H K W P),
      ∀ {t φ : ℝ}, 0 < φ → r ≤ t + φ * A → t + φ * B ≤ T →
        |Var[hW.wienerIntegralL2 T.toNNReal
            (toTimeLp T.toNNReal (fun τ ↦ G ((τ - t) / φ))); P] -
            φ ^ (2 * H * K) * singularKernelVar H K G| ≤
          C * φ ^ 2 := by
  obtain ⟨C, hC_pos, hC⟩ := regInt_kernel_integrable_and_bound hH0.le hK1 hr hG
  refine ⟨C, hC_pos, fun {Ω} _ {W} {P} hW {t φ} hφ hlo hhi ↦ ?_⟩
  have hT : 0 ≤ T := by nlinarith [hG.A_neg, hG.B_pos]
  have hlo' : 0 < t + φ * A := lt_of_lt_of_le hr hlo
  have hvar := variance_wienerIntegralL2_kernel_eq hH0 hH1 hK0 hK1 hHK hT hG hφ hlo' hhi hW
  have hreg_le := (hC hφ hlo hhi).2
  have hae_ne : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ p.2 := by
    simpa only [Measure.volume_eq_prod] using ae_ne_prod_volume (volume : Measure ℝ) volume
  have heq_reg :
      (∫ p : ℝ × ℝ, G p.1 * G p.2 *
          (bifbmKernelAlpha H K *
            ((t + φ * p.1) ^ (2 * H) + (t + φ * p.2) ^ (2 * H)) ^ (K - 2) *
            ((t + φ * p.1) * (t + φ * p.2)) ^ (2 * H - 1))) =
        ∫ p : ℝ × ℝ, G p.1 * G p.2 * bifbmRegKernelVal H K (t + φ * p.1) (t + φ * p.2) := by
    refine integral_congr_ae ?_
    filter_upwards [hae_ne] with p hne
    have huv : t + φ * p.1 ≠ t + φ * p.2 := fun heq ↦
      hne (mul_left_cancel₀ hφ.ne' (add_left_cancel heq))
    simp only [bifbmRegKernelVal, huv, ↓reduceIte]
  rw [hvar, heq_reg, add_sub_cancel_right, abs_mul, abs_of_pos (sq_pos_of_pos hφ),
    mul_comm (φ ^ 2)]
  exact mul_le_mul_of_nonneg_right hreg_le (sq_nonneg φ)

/-- Uniform interior variance upper bound for forward scaled compact kernels:
`Var[I_T(W)(G((· - t)/φ)); P] ≤ C (φ² + φ^{2 H K})`. -/
theorem variance_wienerIntegralL2_kernel_le {H K A B r T : ℝ} {G : ℝ → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (hr : 0 < r) (hG : IsCompactKernel A B G) :
    ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
      (hW : IsBifractionalBrownianMotion H K W P),
      ∀ {t φ : ℝ}, 0 < φ → r ≤ t + φ * A → t + φ * B ≤ T →
        Var[hW.wienerIntegralL2 T.toNNReal
            (toTimeLp T.toNNReal (fun τ ↦ G ((τ - t) / φ))); P] ≤
          C * (φ ^ 2 + φ ^ (2 * H * K)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    abs_variance_wienerIntegralL2_kernel_sub_le (T := T) hH0 hH1 hK0 hK1 hHK hr hG
  let σ₂ : ℝ := singularKernelVar H K G
  have hσ_pos : 0 < σ₂ := hG.singularKernelVar_pos hH0 hH1 hK0 hK1 hHK
  refine ⟨max C₀ σ₂, lt_of_lt_of_le hC₀_pos (le_max_left _ _),
    fun {Ω} _ {W} {P} hW {t φ} hφ hlo hhi ↦ ?_⟩
  have hsub := hC₀ hW hφ hlo hhi
  have htri : Var[hW.wienerIntegralL2 T.toNNReal
        (toTimeLp T.toNNReal (fun τ ↦ G ((τ - t) / φ))); P] ≤
      |Var[hW.wienerIntegralL2 T.toNNReal
          (toTimeLp T.toNNReal (fun τ ↦ G ((τ - t) / φ))); P] -
        φ ^ (2 * H * K) * σ₂| + φ ^ (2 * H * K) * σ₂ := by
    linarith [le_abs_self (Var[hW.wienerIntegralL2 T.toNNReal
      (toTimeLp T.toNNReal (fun τ ↦ G ((τ - t) / φ))); P] - φ ^ (2 * H * K) * σ₂)]
  calc Var[hW.wienerIntegralL2 T.toNNReal
          (toTimeLp T.toNNReal (fun τ ↦ G ((τ - t) / φ))); P]
      ≤ |Var[hW.wienerIntegralL2 T.toNNReal
            (toTimeLp T.toNNReal (fun τ ↦ G ((τ - t) / φ))); P] -
          φ ^ (2 * H * K) * σ₂| + φ ^ (2 * H * K) * σ₂ := htri
    _ ≤ C₀ * φ ^ 2 + φ ^ (2 * H * K) * σ₂ := add_le_add hsub le_rfl
    _ ≤ max C₀ σ₂ * φ ^ 2 + max C₀ σ₂ * φ ^ (2 * H * K) := by
        refine add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg φ)) ?_
        rw [mul_comm (φ ^ (2 * H * K)) σ₂]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hφ.le _)
    _ = max C₀ σ₂ * (φ ^ 2 + φ ^ (2 * H * K)) := by ring

/-- Uniform interior variance upper bound for the reversed-argument kernel `G ((t - s) / φ)`:
`Var[I_T(W)(G((t - ·)/φ)); P] ≤ C (φ² + φ^{2 H K})`. -/
theorem variance_wienerIntegralL2_revKernel_le {H K A B r T : ℝ} {G : ℝ → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (hr : 0 < r) (hG : IsCompactKernel A B G) :
    ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
      (hW : IsBifractionalBrownianMotion H K W P),
      ∀ {t φ : ℝ}, 0 < φ → r ≤ t - φ * B → t - φ * A ≤ T →
        Var[hW.wienerIntegralL2 T.toNNReal
            (toTimeLp T.toNNReal (fun s ↦ G ((t - s) / φ))); P] ≤
          C * (φ ^ 2 + φ ^ (2 * H * K)) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    variance_wienerIntegralL2_kernel_le (T := T) hH0 hH1 hK0 hK1 hHK hr hG.neg
  refine ⟨C, hC_pos, fun {Ω} _ {W} {P} hW {t φ} hφ hlo hhi ↦ ?_⟩
  have hcongr : (fun s : ℝ ↦ G ((t - s) / φ)) = fun s : ℝ ↦ G (-((s - t) / φ)) := by
    ext s; rw [show -((s - t) / φ) = (t - s) / φ by ring]
  rw [hcongr]
  exact hC hW hφ (by linarith : r ≤ t + φ * (-B)) (by linarith : t + φ * (-A) ≤ T)

/-- Convergence of the scaled variance `φ^{-2 H K} Var[I_T(W)(G((· - t)/φ)); P]` to the singular
asymptotic variance `singularKernelVar H K G > 0` at every interior point `0 < t < T` as
`φ → 0⁺`. -/
theorem tendsto_scaled_variance_wienerIntegralL2_kernel {ι : Type*} {l : Filter ι}
    {Ω : Type*} [MeasurableSpace Ω] {H K A B T t : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {G : ℝ → ℝ} {φ : ι → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (ht0 : 0 < t) (htT : t < T) (hG : IsCompactKernel A B G)
    (hW : IsBifractionalBrownianMotion H K W P)
    (hφ_pos : ∀ᶠ i in l, 0 < φ i) (hφ_tend : Tendsto φ l (𝓝 0)) :
    Tendsto (fun i ↦ φ i ^ (-(2 * H * K)) *
      Var[hW.wienerIntegralL2 T.toNNReal
        (toTimeLp T.toNNReal (fun τ ↦ G ((τ - t) / φ i))); P])
      l (𝓝 (singularKernelVar H K G)) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    abs_variance_wienerIntegralL2_kernel_sub_le (T := T) hH0 hH1 hK0 hK1 hHK (half_pos ht0) hG
  have hev_lo : ∀ᶠ i in l, t / 2 ≤ t + φ i * A := by
    have htend : Tendsto (fun i ↦ t + φ i * A) l (𝓝 t) := by
      simpa using tendsto_const_nhds.add (hφ_tend.mul_const A)
    exact htend.eventually (le_mem_nhds (by linarith))
  have hev_hi : ∀ᶠ i in l, t + φ i * B ≤ T := by
    have htend : Tendsto (fun i ↦ t + φ i * B) l (𝓝 t) := by
      simpa using tendsto_const_nhds.add (hφ_tend.mul_const B)
    exact htend.eventually (ge_mem_nhds htT)
  have hexp_pos : 0 < 2 - 2 * H * K := by nlinarith
  have htend_rem : Tendsto (fun i ↦ C * φ i ^ (2 - 2 * H * K)) l (𝓝 0) := by
    have hpow : Tendsto (fun i ↦ φ i ^ (2 - 2 * H * K)) l (𝓝 ((0 : ℝ) ^ (2 - 2 * H * K))) :=
      (Real.continuous_rpow_const hexp_pos.le).tendsto 0 |>.comp hφ_tend
    rw [Real.zero_rpow hexp_pos.ne'] at hpow
    simpa only [mul_zero] using hpow.const_mul C
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [hφ_pos, hev_lo, hev_hi, htend_rem.eventually (Metric.ball_mem_nhds 0 hε)]
    with i hφi hlo hhi hrem
  have hsub := hC hW hφi hlo hhi
  have hcancel : φ i ^ (-(2 * H * K)) * φ i ^ (2 * H * K) = 1 := by
    rw [← Real.rpow_add hφi, neg_add_cancel, Real.rpow_zero]
  have hpow2 : φ i ^ (-(2 * H * K)) * φ i ^ 2 = φ i ^ (2 - 2 * H * K) := by
    rw [← Real.rpow_natCast (φ i) 2, ← Real.rpow_add hφi]
    congr 1; ring
  have hdiff : φ i ^ (-(2 * H * K)) *
        Var[hW.wienerIntegralL2 T.toNNReal
          (toTimeLp T.toNNReal (fun τ ↦ G ((τ - t) / φ i))); P] -
      singularKernelVar H K G =
      φ i ^ (-(2 * H * K)) * (Var[hW.wienerIntegralL2 T.toNNReal
          (toTimeLp T.toNNReal (fun τ ↦ G ((τ - t) / φ i))); P] -
        φ i ^ (2 * H * K) * singularKernelVar H K G) := by
    rw [mul_sub, ← mul_assoc, hcancel, one_mul]
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hφi _)]
  have hle1 : φ i ^ (-(2 * H * K)) *
      |Var[hW.wienerIntegralL2 T.toNNReal
          (toTimeLp T.toNNReal (fun τ ↦ G ((τ - t) / φ i))); P] -
        φ i ^ (2 * H * K) * singularKernelVar H K G| ≤ C * φ i ^ (2 - 2 * H * K) := by
    calc φ i ^ (-(2 * H * K)) *
          |Var[hW.wienerIntegralL2 T.toNNReal
              (toTimeLp T.toNNReal (fun τ ↦ G ((τ - t) / φ i))); P] -
            φ i ^ (2 * H * K) * singularKernelVar H K G|
        ≤ φ i ^ (-(2 * H * K)) * (C * φ i ^ 2) :=
          mul_le_mul_of_nonneg_left hsub (Real.rpow_nonneg hφi.le _)
      _ = C * (φ i ^ (-(2 * H * K)) * φ i ^ 2) := by ring
      _ = C * φ i ^ (2 - 2 * H * K) := by rw [hpow2]
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg hφi.le _))] at hrem
  exact hle1.trans_lt hrem

end Papers.arxiv_2406_07889
