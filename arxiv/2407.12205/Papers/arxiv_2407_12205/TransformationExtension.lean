module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Imanuvilov, Masahiro Yamamoto,
   "One-dimensional coefficient inverse problems by transformation operators", arXiv:2407.12205,
   https://arxiv.org/abs/2407.12205, DOI: https://doi.org/10.1088/1361-6420/adcf13. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2407_12205.Defs
public import Papers.arxiv_2407_12205.Goursat

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Papers.arxiv_2407_12205.GoursatRegularity
import Papers.arxiv_2407_12205.GoursatVolterra
import Papers.arxiv_2407_12205.Transformation
import Papers.arxiv_2407_12205.UniqueContinuation1D

/-!
# Local Coefficient Extension Lemma (`Lemma 3` / `\label{2.9}`)

Formalizes the local extension argument `Lemma 3` (`lemma3_extension` and its homogeneous
Neumann specialization `lemma3_2_9`), extending agreement `P = Q` past `x₀ ∈ [0, ℓ)` to
`(x₀, x₀ + ε)` using `lemma2_main`, `unique_continuation_1d`, `(2.10)` (`dxx_integral_transformOp`),
`(2.11)` (`goursatKernel_eq_zero_of_eqOn`), and `(2.19)` (`goursatKernel_bound_2_19`), together with
a joint non-vacuity witness `lemma3_extension_nonvacuous`.

## Main declarations

* `Papers.«arxiv-2407.12205».lemma3_extension`: local extension of `P = Q` from `(0, x₀)` to
  `(x₀, x₀ + ε)` under `(2.9)` and invertible spatial data at `t = 0` or `t = T`.
* `Papers.«arxiv-2407.12205».lemma3_2_9`: specialization of `lemma3_extension` to `x₀ ∈ (0, ℓ)`
  with homogeneous Neumann data `∂_x u^k(t, 0) = 0`.
* `Papers.«arxiv-2407.12205».lemma3_extension_nonvacuous`: joint non-vacuity witness.

## Source correspondence

* `main.tex` (`arXiv:2407.12205v1`):
  - Section 2, Lemma 3 (`\label{2.9}`, lines 891–1117): `lemma3_extension`, `lemma3_2_9`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_12205

open Filter Matrix MeasureTheory Set Topology
open scoped Interval

/-! ### 1. Matrix Norm Bounds, Matrix Integral Assembly, and Kernel MVT -/

section ExtensionHelpers

private lemma intervalIntegrable_of_continuousOn_Icc {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable f volume a b :=
  (uIcc_of_le hab ▸ hf).intervalIntegrable

private lemma continuousOn_sum_fin {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] {N : ℕ} {s : Set α}
    (f : Fin N → α → β) (hf : ∀ k : Fin N, ContinuousOn (f k) s) :
    ContinuousOn (fun a ↦ ∑ k : Fin N, f k a) s := by
  refine Finset.induction_on (Finset.univ : Finset (Fin N)) continuousOn_const ?_
  intro k t hkt ih
  exact ((hf k).add ih).congr fun a _ ↦ by simp [Finset.sum_insert hkt]

private lemma continuousOn_finset_sum' {ι α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β} {t : Set α}
    (hf : ∀ k ∈ s, ContinuousOn (f k) t) :
    ContinuousOn (fun a ↦ ∑ k ∈ s, f k a) t := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousOn_const
  | insert k s hkt ih =>
      simp only [Finset.sum_insert hkt]
      exact (hf k (Finset.mem_insert_self k s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousOn_finset_prod' {ι α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [CommMonoid β] [ContinuousMul β] (s : Finset ι) {f : ι → α → β} {t : Set α}
    (hf : ∀ k ∈ s, ContinuousOn (f k) t) :
    ContinuousOn (fun a ↦ ∏ k ∈ s, f k a) t := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousOn_const
  | insert k s hkt ih =>
      simp only [Finset.prod_insert hkt]
      exact (hf k (Finset.mem_insert_self k s)).mul
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

end ExtensionHelpers

section NormedExtensionProofs

open scoped Matrix.Norms.Operator

private lemma continuousOn_matrix_inv_Icc {N : ℕ} {ℓ : ℝ}
    {B : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hBc : ContinuousOn B (Icc 0 ℓ))
    (hdet : ∀ x ∈ Icc 0 ℓ, (B x).det ≠ 0) :
    ContinuousOn (fun x ↦ (B x)⁻¹) (Icc 0 ℓ) := by
  rw [continuousOn_matrix_iff] at hBc ⊢
  intro i j
  have hdet_c : ContinuousOn (fun x ↦ (B x).det) (Icc 0 ℓ) := by
    simp only [Matrix.det_apply]
    refine continuousOn_finset_sum' Finset.univ fun σ _ ↦ ?_
    have hp := continuousOn_finset_prod' Finset.univ fun r _ ↦ hBc (σ r) r
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
    · simpa [hσ] using hp
    · simpa [hσ] using hp.neg
  have hadj_c : ContinuousOn (fun x ↦ (B x).adjugate i j) (Icc 0 ℓ) := by
    simp only [Matrix.adjugate_apply, Matrix.det_apply, Matrix.updateRow_apply]
    refine continuousOn_finset_sum' Finset.univ fun σ _ ↦ ?_
    have hp : ContinuousOn (fun x ↦ ∏ r : Fin N,
        if σ r = j then Pi.single i (1 : ℂ) r else B x (σ r) r) (Icc 0 ℓ) := by
      refine continuousOn_finset_prod' Finset.univ fun r _ ↦ ?_
      by_cases hσr : σ r = j
      · simp only [hσr, ↓reduceIte]
        exact continuousOn_const
      · simp only [hσr, ↓reduceIte]
        exact hBc (σ r) r
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
    · simpa [hσ] using hp
    · simpa [hσ] using hp.neg
  exact ((hdet_c.inv₀ hdet).mul hadj_c).congr fun x _ ↦ by
    simp [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]

private lemma goursatKernel_norm_le_of_eqOn {N : ℕ} {ℓ x₀ x : ℝ} (hℓ : 0 < ℓ)
    (hx₀ : 0 ≤ x₀) (hx₀x : x₀ ≤ x) (hxℓ : x ≤ ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC1MatrixOn ℓ P) (hQ : IsC1MatrixOn ℓ Q)
    (hPQ : ∀ r ∈ Ioo 0 x₀, P r = Q r)
    {C_K : ℝ} (hCK : ∀ z ∈ Icc 0 ℓ,
      (∀ p ∈ omegaSub z, ‖goursatKernel ℓ P Q p.1 p.2‖ ≤ C_K * supNormIcc z (Q - P)) ∧
      (∀ p ∈ omegaSub z, ‖goursatKernelDx ℓ P Q p.1 p.2‖ ≤ C_K * supNormIcc z (Q - P)))
    (y : ℝ) (hy : y ∈ Icc 0 x₀) :
    ‖goursatKernel ℓ P Q x y‖ ≤ C_K * (x - x₀) * supNormIcc x (Q - P) := by
  let K := goursatKernel ℓ P Q
  have hxℓ_mem : x ∈ Icc 0 ℓ := ⟨hx₀.trans hx₀x, hxℓ⟩
  rcases eq_or_lt_of_le hx₀ with rfl | hx₀_pos
  · have hy0 : y = 0 := le_antisymm hy.2 hy.1
    subst hy0
    rw [sub_zero]
    have hKx0 : K x 0 = K x 0 - K 0 0 := by
      dsimp only [K]
      rw [goursatKernel_zero_zero hℓ.le hP.isC0MatrixOn hQ.isC0MatrixOn, sub_zero]
    have hderiv : ∀ r ∈ Icc 0 x, HasDerivWithinAt (fun s ↦ K s 0)
        (goursatKernelDx ℓ P Q r 0) (Icc 0 x) r := fun r hr ↦
      (hasDerivWithinAt_goursatKernel_x hℓ hP.isC0MatrixOn hQ.isC0MatrixOn
        (mem_omegaClosed_iff.mpr ⟨le_rfl, hr.1, hr.2.trans hxℓ⟩)).mono
        (Icc_subset_Icc_right hxℓ)
    have hbound : ∀ r ∈ Icc 0 x, ‖goursatKernelDx ℓ P Q r 0‖ ≤ C_K * supNormIcc x (Q - P) :=
      fun r hr ↦ (hCK x hxℓ_mem).2 (r, 0) (mem_omegaSub_iff.mpr ⟨le_rfl, hr.1, hr.2⟩)
    have hmv := (convex_Icc 0 x).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      (left_mem_Icc.mpr hx₀x) (right_mem_Icc.mpr hx₀x)
    simp only [sub_zero, Real.norm_of_nonneg hx₀x] at hmv
    calc ‖K x 0‖ = ‖K x 0 - K 0 0‖ := congrArg norm hKx0
      _ ≤ (C_K * supNormIcc x (Q - P)) * x := hmv
      _ = C_K * x * supNormIcc x (Q - P) := by ring
  · have hx₀_mem : x₀ ∈ Icc 0 ℓ := ⟨hx₀, hx₀x.trans hxℓ⟩
    have hPQ_Icc : ∀ r ∈ Icc 0 x₀, P r = Q r :=
      EqOn.of_subset_closure hPQ (isC0MatrixOn_iff_continuousOn.mp hP.isC0MatrixOn |>.mono
        (Icc_subset_Icc_right hx₀_mem.2))
        (isC0MatrixOn_iff_continuousOn.mp hQ.isC0MatrixOn |>.mono (Icc_subset_Icc_right hx₀_mem.2))
        Ioo_subset_Icc_self (by rw [closure_Ioo hx₀_pos.ne])
    have hKx₀ : K x₀ y = 0 := goursatKernel_eq_zero_of_eqOn hℓ.le hP.isC0MatrixOn hQ.isC0MatrixOn
      hx₀_mem hPQ_Icc (x₀, y) (mem_omegaSub_iff.mpr ⟨hy.1, hy.2, le_rfl⟩)
    have hderiv : ∀ r ∈ Icc x₀ x, HasDerivWithinAt (fun s ↦ K s y)
        (goursatKernelDx ℓ P Q r y) (Icc x₀ x) r := fun r hr ↦
      (hasDerivWithinAt_goursatKernel_x hℓ hP.isC0MatrixOn hQ.isC0MatrixOn
        (mem_omegaClosed_iff.mpr ⟨hy.1, hy.2.trans hr.1, hr.2.trans hxℓ⟩)).mono
        (Icc_subset_Icc hy.2 hxℓ)
    have hbound : ∀ r ∈ Icc x₀ x, ‖goursatKernelDx ℓ P Q r y‖ ≤ C_K * supNormIcc x (Q - P) :=
      fun r hr ↦ (hCK x hxℓ_mem).2 (r, y) (mem_omegaSub_iff.mpr ⟨hy.1, hy.2.trans hr.1, hr.2⟩)
    have hmv := (convex_Icc x₀ x).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      (left_mem_Icc.mpr hx₀x) (right_mem_Icc.mpr hx₀x)
    rw [hKx₀, sub_zero, Real.norm_of_nonneg (sub_nonneg.mpr hx₀x)] at hmv
    calc ‖K x y‖ ≤ (C_K * supNormIcc x (Q - P)) * (x - x₀) := hmv
      _ = C_K * (x - x₀) * supNormIcc x (Q - P) := by ring

private lemma lemma3_extension_at_time {N : ℕ} {σ : ℂ} {T ℓ x₀ δ t₀ : ℝ}
    (hT : 0 < T) (hℓ : 0 < ℓ) (hx₀ : x₀ ∈ Ico 0 ℓ) (hδ : δ ∈ Ioo 0 (ℓ - x₀))
    (ht₀ : t₀ ∈ Icc 0 T)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC1MatrixOn ℓ P) (hQ : IsC1MatrixOn ℓ Q)
    {u uTilde : Fin N → ℝ → ℝ → (Fin N → ℂ)}
    (hu : ∀ k, IsC12On T ℓ (u k)) (huT : ∀ k, IsC12On T ℓ (uTilde k))
    (hPDE_u : ∀ k, ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, evolutionOp σ T ℓ P (u k) t x = 0)
    (hPDE_uT : ∀ k, ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, evolutionOp σ T ℓ Q (uTilde k) t x = 0)
    (hK0 : ∀ k, ∀ x ∈ Ioo 0 (x₀ + δ), ∀ t ∈ Ioo 0 T,
      goursatKernel ℓ P Q x 0 *ᵥ dx ℓ (u k) t 0 = 0)
    (hPQ_init : ∀ x ∈ Ioo 0 x₀, P x = Q x)
    (hdir : ∀ k, ∀ t ∈ Ioo 0 T, u k t 0 = uTilde k t 0)
    (hneu : ∀ k, ∀ t ∈ Ioo 0 T, dx ℓ (u k) t 0 = dx ℓ (uTilde k) t 0)
    (hdet : ∀ x ∈ Icc 0 ℓ, (Matrix.of fun i k ↦ u k t₀ x i).det ≠ 0)
    (heq_t₀ : ∀ k, ∀ x ∈ Ioo 0 ℓ, u k t₀ x = uTilde k t₀ x) :
    ∃ ε > 0, x₀ + ε ≤ ℓ ∧ ∀ x ∈ Ioo x₀ (x₀ + ε), P x = Q x := by
  let ℓ₁ : ℝ := x₀ + δ
  have hℓ₁_pos : 0 < ℓ₁ := by linarith [hx₀.1, hδ.1]
  have hℓ₁_lt : ℓ₁ < ℓ := by linarith [hδ.2]
  have hℓ₁_le : ℓ₁ ≤ ℓ := hℓ₁_lt.le
  let K := goursatKernel ℓ P Q
  let v : Fin N → ℝ → ℝ → (Fin N → ℂ) := fun k ↦ transformOp K (u k)
  let w : Fin N → ℝ → ℝ → (Fin N → ℂ) := fun k ↦ uTilde k - v k
  have hl2 : ∀ k, IsC12On T ℓ (v k) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, evolutionOp σ T ℓ Q (v k) t x =
        -(K x 0 *ᵥ dx ℓ (u k) t 0)) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, evolutionOp σ T ℓ Q (v k) t x =
        -(K x 0 *ᵥ dx ℓ (u k) t 0)) ∧
      (∀ t ∈ Icc 0 T, dx ℓ (v k) t 0 = dx ℓ (u k) t 0) ∧
      (∀ t ∈ Icc 0 T, v k t 0 = u k t 0) :=
    fun k ↦ lemma2_main hT hℓ hP hQ (hu k) (hPDE_u k)
  have hw_c12 : ∀ k, IsC12On T ℓ (w k) := fun k ↦ (huT k).sub hT hℓ (hl2 k).1
  have hQ₁ : IsC0MatrixOn ℓ₁ Q := (isC0MatrixOn_def ℓ₁ Q).mpr fun i j ↦
    ((isC0MatrixOn_def ℓ Q).mp hQ.isC0MatrixOn i j).mono (Icc_subset_Icc_right hℓ₁_le)
  have hv_eq_uT : ∀ k, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ₁, v k t x = uTilde k t x := by
    intro k
    have hmono := (hw_c12 k).mono_rectangle hT hℓ₁_pos le_rfl hℓ₁_le
    have hsol : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ₁, evolutionOp σ T ℓ₁ Q (w k) t x = 0 := by
      intro t ht x hx
      have htI := Ioo_subset_Icc_self ht
      have hxI₁ := Ioo_subset_Icc_self hx
      have hx_ℓ : x ∈ Ioo 0 ℓ := ⟨hx.1, hx.2.trans hℓ₁_lt⟩
      have hxI := Ioo_subset_Icc_self hx_ℓ
      have hsub_ev : evolutionOp σ T ℓ Q (w k) t x =
          evolutionOp σ T ℓ Q (uTilde k) t x - evolutionOp σ T ℓ Q (v k) t x := by
        rw [evolutionOp_def, evolutionOp_def, evolutionOp_def]
        change σ • dt T (uTilde k - v k) t x - dxx ℓ (uTilde k - v k) t x +
            Q x *ᵥ (uTilde k - v k) t x =
          (σ • dt T (uTilde k) t x - dxx ℓ (uTilde k) t x + Q x *ᵥ uTilde k t x) -
            (σ • dt T (v k) t x - dxx ℓ (v k) t x + Q x *ᵥ v k t x)
        rw [(huT k).dt_sub hT (hl2 k).1 htI hxI, (huT k).dxx_sub hℓ (hl2 k).1 htI hxI]
        simp only [Pi.sub_apply, Matrix.mulVec_sub, smul_sub]
        abel
      rw [evolutionOp_def, hmono.2.1 t htI x hxI₁, hmono.2.2.2 t htI x hxI₁, ← evolutionOp_def,
        hsub_ev, hPDE_uT k t ht x hx_ℓ, (hl2 k).2.1 t ht x hx_ℓ, hK0 k x hx t ht, neg_zero,
        sub_zero]
    have hdir_w : ∀ t ∈ Ioo 0 T, w k t 0 = 0 := fun t ht ↦ by
      dsimp only [w, Pi.sub_apply]
      rw [(hl2 k).2.2.2.2 t (Ioo_subset_Icc_self ht), hdir k t ht, sub_self]
    have hneu_w : ∀ t ∈ Ioo 0 T, dx ℓ₁ (w k) t 0 = 0 := fun t ht ↦ by
      have htI := Ioo_subset_Icc_self ht
      rw [hmono.2.2.1 t htI 0 (left_mem_Icc.mpr hℓ₁_pos.le)]
      change dx ℓ (uTilde k - v k) t 0 = 0
      rw [(huT k).dx_sub hℓ (hl2 k).1 htI (left_mem_Icc.mpr hℓ.le),
        (hl2 k).2.2.2.1 t htI, hneu k t ht, sub_self]
    have hzero := unique_continuation_1d hT hℓ₁_pos hQ₁ hmono.1 hsol hdir_w hneu_w
    intro t ht x hx
    exact (sub_eq_zero.mp (hzero t ht x hx)).symm
  let Iu : Fin N → ℝ → ℝ → (Fin N → ℂ) := fun k t x ↦ ∫ y in (0 : ℝ)..x, K x y *ᵥ u k t y
  have hIu_c12 : ∀ k, IsC12On T ℓ (Iu k) := fun k ↦ by
    have heq : Iu k = v k - u k := by funext t x; simp [Iu, v, transformOp_apply]
    exact heq ▸ (hl2 k).1.sub hT hℓ (hu k)
  have hIu_t₀_zero : ∀ k, ∀ x ∈ Icc 0 ℓ₁, Iu k t₀ x = 0 := fun k x hx ↦ by
    have heq_Icc : ∀ y ∈ Icc 0 ℓ, u k t₀ y = uTilde k t₀ y :=
      EqOn.of_subset_closure (heq_t₀ k)
        ((hu k).continuousOn.comp (Continuous.prodMk continuous_const continuous_id).continuousOn
          fun y hy ↦ ⟨ht₀, hy⟩)
        ((huT k).continuousOn.comp (Continuous.prodMk continuous_const continuous_id).continuousOn
          fun y hy ↦ ⟨ht₀, hy⟩)
        Ioo_subset_Icc_self (by rw [closure_Ioo hℓ.ne])
    have hv := hv_eq_uT k t₀ ht₀ x hx
    dsimp only [v] at hv
    rw [transformOp_apply, heq_Icc x ⟨hx.1, hx.2.trans hℓ₁_le⟩] at hv
    exact add_eq_left.mp hv
  have hdxx_Iu_zero : ∀ k, ∀ x ∈ Icc 0 ℓ₁, dxx ℓ (Iu k) t₀ x = 0 := fun k x hx ↦ by
    have hmono := (hIu_c12 k).mono_rectangle hT hℓ₁_pos le_rfl hℓ₁_le
    rw [← hmono.2.2.2 t₀ ht₀ x hx]
    have hdx0 : ∀ y ∈ Icc 0 ℓ₁, dx ℓ₁ (Iu k) t₀ y = 0 := fun y hy ↦ by
      rw [dx_def, derivWithin_congr (fun s hs ↦ hIu_t₀_zero k s hs) (hIu_t₀_zero k y hy)]
      simp
    rw [dxx_def, derivWithin_congr hdx0 (hdx0 x hx)]
    simp
  have hK_c := (goursatKernel_contDiffOn_two hℓ hP hQ).continuousOn
  have hK0_t₀ : ∀ k, ∀ x ∈ Icc 0 ℓ₁, K x 0 *ᵥ dx ℓ (u k) t₀ 0 = 0 := fun k x hx ↦ by
    have hIoo_x : ∀ r ∈ Ioo 0 ℓ₁, K r 0 *ᵥ dx ℓ (u k) t₀ 0 = 0 := fun r hr ↦ by
      have hcont_t : ContinuousOn (fun t ↦ K r 0 *ᵥ dx ℓ (u k) t 0) (Icc 0 T) := by
        refine continuousOn_pi.mpr fun i ↦ continuousOn_sum_fin _ fun j ↦ ?_
        have hdx_c : ContinuousOn (fun t ↦ dx ℓ (u k) t 0 j) (Icc 0 T) :=
          (continuousOn_pi.mp (hu k).continuousOn_dx j).comp
            (continuous_id.prodMk continuous_const).continuousOn fun t ht ↦
            ⟨ht, left_mem_Icc.mpr hℓ.le⟩
        exact continuousOn_const.mul hdx_c
      exact EqOn.of_subset_closure (fun t ht ↦ hK0 k r hr t ht) hcont_t continuousOn_const
        Ioo_subset_Icc_self (by rw [closure_Ioo hT.ne]) ht₀
    have hcont_x : ContinuousOn (fun r ↦ K r 0 *ᵥ dx ℓ (u k) t₀ 0) (Icc 0 ℓ₁) := by
      have hK_mat := continuousOn_matrix_iff.mp hK_c
      refine continuousOn_pi.mpr fun i ↦ continuousOn_sum_fin _ fun j ↦ ?_
      have hKr : ContinuousOn (fun r ↦ K r 0 i j) (Icc 0 ℓ₁) :=
        (hK_mat i j).comp (continuous_id.prodMk continuous_const).continuousOn fun r hr ↦
          mem_omegaClosed_iff.mpr ⟨le_rfl, hr.1, hr.2.trans hℓ₁_le⟩
      exact hKr.mul continuousOn_const
    exact EqOn.of_subset_closure hIoo_x hcont_x continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo hℓ₁_pos.ne]) hx
  let B : ℝ → Matrix (Fin N) (Fin N) ℂ := fun y ↦ Matrix.of fun i k ↦ u k t₀ y i
  let Bxx : ℝ → Matrix (Fin N) (Fin N) ℂ := fun y ↦ Matrix.of fun i k ↦ dxx ℓ (u k) t₀ y i
  have hB_cont : ContinuousOn B (Icc 0 ℓ) := continuousOn_matrix_iff.mpr fun i k ↦
    (continuousOn_pi.mp (hu k).continuousOn i).comp
      (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨ht₀, hy⟩
  have hBxx_cont : ContinuousOn Bxx (Icc 0 ℓ) := continuousOn_matrix_iff.mpr fun i k ↦
    (continuousOn_pi.mp (hu k).continuousOn_dxx i).comp
      (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨ht₀, hy⟩
  have hBinv_cont : ContinuousOn (fun x ↦ (B x)⁻¹) (Icc 0 ℓ) :=
    continuousOn_matrix_inv_Icc hB_cont hdet
  have hP_cont : ContinuousOn P (Icc 0 ℓ) := isC0MatrixOn_iff_continuousOn.mp hP.isC0MatrixOn
  have hQ_cont : ContinuousOn Q (Icc 0 ℓ) := isC0MatrixOn_iff_continuousOn.mp hQ.isC0MatrixOn
  have hBBp : ∀ x ∈ Icc 0 ℓ₁,
      (Q x - P x) * B x + (∫ y in (0 : ℝ)..x, (Q x * K x y - K x y * P y) * B y) +
        ∫ y in (0 : ℝ)..x, K x y * Bxx y = 0 := by
    intro x hx
    have hxℓ : x ∈ Icc 0 ℓ := ⟨hx.1, hx.2.trans hℓ₁_le⟩
    have hK_xy_c : ContinuousOn (fun y ↦ K x y) (Icc 0 x) :=
      hK_c.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦
        mem_omegaClosed_iff.mpr ⟨hy.1, hy.2, hxℓ.2⟩
    have hM1_c : ContinuousOn (fun y ↦ (Q x * K x y - K x y * P y) * B y) (Icc 0 x) :=
      (((continuousOn_const.mul hK_xy_c).sub (hK_xy_c.mul (hP_cont.mono
        (Icc_subset_Icc_right hxℓ.2)))).mul (hB_cont.mono (Icc_subset_Icc_right hxℓ.2)))
    have hM2_c : ContinuousOn (fun y ↦ K x y * Bxx y) (Icc 0 x) :=
      hK_xy_c.mul (hBxx_cont.mono (Icc_subset_Icc_right hxℓ.2))
    ext i k
    have hdxx := dxx_integral_transformOp hT hℓ hP hQ (hu k) t₀ ht₀ x hxℓ
    change dxx ℓ (Iu k) t₀ x = (Q x - P x) *ᵥ u k t₀ x +
        (∫ y in (0 : ℝ)..x, (Q x * K x y - K x y * P y) *ᵥ u k t₀ y) +
        K x 0 *ᵥ dx ℓ (u k) t₀ 0 + ∫ y in (0 : ℝ)..x, K x y *ᵥ dxx ℓ (u k) t₀ y at hdxx
    rw [hdxx_Iu_zero k x hx, hK0_t₀ k x hx, add_zero] at hdxx
    have hci := congrFun hdxx.symm i
    simp only [Pi.zero_apply, Pi.add_apply] at hci
    have hent1 : ((Q x - P x) * B x) i k = ((Q x - P x) *ᵥ u k t₀ x) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, B]
    let hproj : (Fin N → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (ι := Fin N)
      (φ := fun _ ↦ ℂ) i
    have hQKP_mat : ContinuousOn (fun y ↦ Q x * K x y - K x y * P y) (Icc 0 x) :=
      (continuousOn_const.mul hK_xy_c).sub
        (hK_xy_c.mul (hP_cont.mono (Icc_subset_Icc_right hxℓ.2)))
    have hi1_vec : IntervalIntegrable (fun y ↦ (Q x * K x y - K x y * P y) *ᵥ u k t₀ y)
        volume 0 x :=
      intervalIntegrable_of_continuousOn_Icc hx.1 (continuousOn_pi.mpr fun a ↦ by
        simp only [Matrix.mulVec, dotProduct]
        refine continuousOn_sum_fin _ fun j ↦ ?_
        have hcM := (continuousOn_matrix_iff.mp hQKP_mat) a j
        have hcu : ContinuousOn (fun y ↦ u k t₀ y j) (Icc 0 x) :=
          (continuousOn_pi.mp (hu k).continuousOn j).comp
            (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦
            ⟨ht₀, hy.1, hy.2.trans hxℓ.2⟩
        exact hcM.mul hcu)
    have hi2_vec : IntervalIntegrable (fun y ↦ K x y *ᵥ dxx ℓ (u k) t₀ y) volume 0 x :=
      intervalIntegrable_of_continuousOn_Icc hx.1 (continuousOn_pi.mpr fun a ↦ by
        simp only [Matrix.mulVec, dotProduct]
        refine continuousOn_sum_fin _ fun j ↦ ?_
        have hcK := (continuousOn_matrix_iff.mp hK_xy_c) a j
        have hcu : ContinuousOn (fun y ↦ dxx ℓ (u k) t₀ y j) (Icc 0 x) :=
          (continuousOn_pi.mp (hu k).continuousOn_dxx j).comp
            (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦
            ⟨ht₀, hy.1, hy.2.trans hxℓ.2⟩
        exact hcK.mul hcu)
    have hent2 : (∫ y in (0 : ℝ)..x, (Q x * K x y - K x y * P y) * B y) i k =
        (∫ y in (0 : ℝ)..x, (Q x * K x y - K x y * P y) *ᵥ u k t₀ y) i := by
      rw [intervalIntegral_matrix_apply (uIcc_of_le hx.1 ▸ hM1_c) i k]
      change (∫ y in (0 : ℝ)..x, ((Q x * K x y - K x y * P y) * B y) i k) =
        hproj (∫ y in (0 : ℝ)..x, (Q x * K x y - K x y * P y) *ᵥ u k t₀ y)
      rw [← hproj.intervalIntegral_comp_comm hi1_vec]
      exact intervalIntegral.integral_congr fun y _ ↦ by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, B, hproj]
    have hent3 : (∫ y in (0 : ℝ)..x, K x y * Bxx y) i k =
        (∫ y in (0 : ℝ)..x, K x y *ᵥ dxx ℓ (u k) t₀ y) i := by
      rw [intervalIntegral_matrix_apply (uIcc_of_le hx.1 ▸ hM2_c) i k]
      change (∫ y in (0 : ℝ)..x, (K x y * Bxx y) i k) =
        hproj (∫ y in (0 : ℝ)..x, K x y *ᵥ dxx ℓ (u k) t₀ y)
      rw [← hproj.intervalIntegral_comp_comm hi2_vec]
      exact intervalIntegral.integral_congr fun y _ ↦ by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Bxx, hproj]
    simp only [Matrix.add_apply, Matrix.zero_apply]
    rw [hent1, hent2, hent3]
    exact hci
  obtain ⟨M_Q, hMQ⟩ := isCompact_Icc.exists_bound_of_continuousOn hQ_cont
  obtain ⟨M_P, hMP⟩ := isCompact_Icc.exists_bound_of_continuousOn hP_cont
  obtain ⟨M_B, hMB⟩ := isCompact_Icc.exists_bound_of_continuousOn hB_cont
  obtain ⟨M_Bxx, hMBxx⟩ := isCompact_Icc.exists_bound_of_continuousOn hBxx_cont
  obtain ⟨M_inv, hMinv⟩ := isCompact_Icc.exists_bound_of_continuousOn hBinv_cont
  have hM_Q0 : 0 ≤ M_Q := (norm_nonneg _).trans (hMQ 0 (left_mem_Icc.mpr hℓ.le))
  have hM_P0 : 0 ≤ M_P := (norm_nonneg _).trans (hMP 0 (left_mem_Icc.mpr hℓ.le))
  have hM_B0 : 0 ≤ M_B := (norm_nonneg _).trans (hMB 0 (left_mem_Icc.mpr hℓ.le))
  have hM_Bxx0 : 0 ≤ M_Bxx := (norm_nonneg _).trans (hMBxx 0 (left_mem_Icc.mpr hℓ.le))
  have hM_inv0 : 0 ≤ M_inv := (norm_nonneg _).trans (hMinv 0 (left_mem_Icc.mpr hℓ.le))
  obtain ⟨C_K, hCK0, hCK⟩ := goursatKernel_bound_2_19 hℓ.le hP.isC0MatrixOn hQ.isC0MatrixOn
  let M_op := ((M_Q + M_P) * M_B + M_Bxx) * M_inv * C_K
  let C_tot := (1 + ℓ) * M_op
  have hM_op0 : 0 ≤ M_op := by positivity
  have hC_tot0 : 0 ≤ C_tot := by positivity
  have hpoint : ∀ x ∈ Icc x₀ ℓ₁, ‖Q x - P x‖ ≤ C_tot * (x - x₀) * supNormIcc x (Q - P) := by
    intro x hx
    have hxℓ : x ∈ Icc 0 ℓ := ⟨hx₀.1.trans hx.1, hx.2.trans hℓ₁_le⟩
    have hx_I := hxℓ
    have hbb := hBBp x ⟨hx₀.1.trans hx.1, hx.2⟩
    rw [add_assoc] at hbb
    have hmul_inv := congrArg (· * (B x)⁻¹) hbb
    rw [zero_mul, add_mul, mul_assoc (Q x - P x) (B x) (B x)⁻¹,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet x hxℓ)), mul_one] at hmul_inv
    have hQP_eq : Q x - P x = -(((∫ y in (0 : ℝ)..x, (Q x * K x y - K x y * P y) * B y) +
        ∫ y in (0 : ℝ)..x, K x y * Bxx y) * (B x)⁻¹) := eq_neg_of_add_eq_zero_left hmul_inv
    have hK_xy_c : ContinuousOn (fun y ↦ K x y) (Icc 0 x) :=
      hK_c.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦
        mem_omegaClosed_iff.mpr ⟨hy.1, hy.2, hxℓ.2⟩
    have hM1_c : ContinuousOn (fun y ↦ (Q x * K x y - K x y * P y) * B y) (Icc 0 x) :=
      (((continuousOn_const.mul hK_xy_c).sub (hK_xy_c.mul (hP_cont.mono
        (Icc_subset_Icc_right hxℓ.2)))).mul (hB_cont.mono (Icc_subset_Icc_right hxℓ.2)))
    have hM2_c : ContinuousOn (fun y ↦ K x y * Bxx y) (Icc 0 x) :=
      hK_xy_c.mul (hBxx_cont.mono (Icc_subset_Icc_right hxℓ.2))
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_continuousOn_Icc hx₀.1 (hM1_c.mono (Icc_subset_Icc_right hx.1)))
      (intervalIntegrable_of_continuousOn_Icc hx.1 (hM1_c.mono (Icc_subset_Icc_left hx₀.1)))
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_continuousOn_Icc hx₀.1 (hM2_c.mono (Icc_subset_Icc_right hx.1)))
      (intervalIntegrable_of_continuousOn_Icc hx.1 (hM2_c.mono (Icc_subset_Icc_left hx₀.1)))
    have hS0 : 0 ≤ supNormIcc x (Q - P) := supNormIcc_nonneg _ _
    have hcomb_bd : ∀ y ∈ Icc 0 x, ∀ {kbd : ℝ}, 0 ≤ kbd → ‖K x y‖ ≤ kbd →
        ‖(Q x * K x y - K x y * P y) * B y‖ + ‖K x y * Bxx y‖ ≤
          ((M_Q + M_P) * M_B + M_Bxx) * kbd := fun y hy {kbd} _hkbd0 hKbd ↦ by
      have hyℓ : y ∈ Icc 0 ℓ := ⟨hy.1, hy.2.trans hxℓ.2⟩
      have h1 : ‖(Q x * K x y - K x y * P y) * B y‖ ≤
          ((M_Q + M_P) * M_B) * kbd := by
        have hsub : ‖Q x * K x y - K x y * P y‖ ≤ (M_Q + M_P) * kbd := by
          calc ‖Q x * K x y - K x y * P y‖
              ≤ ‖Q x * K x y‖ + ‖K x y * P y‖ := norm_sub_le _ _
            _ ≤ ‖Q x‖ * ‖K x y‖ + ‖K x y‖ * ‖P y‖ :=
                add_le_add (Matrix.linfty_opNorm_mul _ _) (Matrix.linfty_opNorm_mul _ _)
            _ ≤ M_Q * kbd + kbd * M_P := by
                have hq := hMQ x hxℓ; have hp := hMP y hyℓ; gcongr
            _ = (M_Q + M_P) * kbd := by ring
        calc ‖(Q x * K x y - K x y * P y) * B y‖
            ≤ ‖Q x * K x y - K x y * P y‖ * ‖B y‖ := Matrix.linfty_opNorm_mul _ _
          _ ≤ ((M_Q + M_P) * kbd) * M_B := by
              have hb := hMB y hyℓ; gcongr
          _ = ((M_Q + M_P) * M_B) * kbd := by ring
      have h2 : ‖K x y * Bxx y‖ ≤ M_Bxx * kbd := by
        calc ‖K x y * Bxx y‖ ≤ ‖K x y‖ * ‖Bxx y‖ := Matrix.linfty_opNorm_mul _ _
          _ ≤ kbd * M_Bxx := by have hbx := hMBxx y hyℓ; gcongr
          _ = M_Bxx * kbd := mul_comm _ _
      linarith [h1, h2]
    have hint_hi : ‖∫ y in x₀..x, (Q x * K x y - K x y * P y) * B y‖ +
        ‖∫ y in x₀..x, K x y * Bxx y‖ ≤ (x - x₀) * (((M_Q + M_P) * M_B + M_Bxx) *
          (C_K * supNormIcc x (Q - P))) := by
      have hbd1 : ∀ y ∈ Icc x₀ x,
          ‖(Q x * K x y - K x y * P y) * B y‖ + ‖K x y * Bxx y‖ ≤
            ((M_Q + M_P) * M_B + M_Bxx) * (C_K * supNormIcc x (Q - P)) := fun y hy ↦
        hcomb_bd y ⟨hx₀.1.trans hy.1, hy.2⟩ (mul_nonneg hCK0 hS0)
          ((hCK x hx_I).1 (x, y) (mem_omegaSub_iff.mpr ⟨hx₀.1.trans hy.1, hy.2, le_rfl⟩))
      calc ‖∫ y in x₀..x, (Q x * K x y - K x y * P y) * B y‖ + ‖∫ y in x₀..x, K x y * Bxx y‖
          ≤ (∫ y in x₀..x, ‖(Q x * K x y - K x y * P y) * B y‖) +
              ∫ y in x₀..x, ‖K x y * Bxx y‖ :=
            add_le_add (intervalIntegral.norm_integral_le_integral_norm hx.1)
              (intervalIntegral.norm_integral_le_integral_norm hx.1)
        _ = ∫ y in x₀..x, (‖(Q x * K x y - K x y * P y) * B y‖ + ‖K x y * Bxx y‖) :=
            (intervalIntegral.integral_add
              (intervalIntegrable_of_continuousOn_Icc hx.1
                ((hM1_c.mono (Icc_subset_Icc_left hx₀.1)).norm))
              (intervalIntegrable_of_continuousOn_Icc hx.1
                ((hM2_c.mono (Icc_subset_Icc_left hx₀.1)).norm))).symm
        _ ≤ ∫ _y in x₀..x, (((M_Q + M_P) * M_B + M_Bxx) * (C_K * supNormIcc x (Q - P))) :=
            intervalIntegral.integral_mono_on hx.1
              ((intervalIntegrable_of_continuousOn_Icc hx.1
                ((hM1_c.mono (Icc_subset_Icc_left hx₀.1)).norm)).add
               (intervalIntegrable_of_continuousOn_Icc hx.1
                ((hM2_c.mono (Icc_subset_Icc_left hx₀.1)).norm)))
              intervalIntegrable_const fun y hy ↦ hbd1 y hy
        _ = (x - x₀) * (((M_Q + M_P) * M_B + M_Bxx) * (C_K * supNormIcc x (Q - P))) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
    have hint_lo : ‖∫ y in (0 : ℝ)..x₀, (Q x * K x y - K x y * P y) * B y‖ +
        ‖∫ y in (0 : ℝ)..x₀, K x y * Bxx y‖ ≤ x₀ * (((M_Q + M_P) * M_B + M_Bxx) *
          (C_K * (x - x₀) * supNormIcc x (Q - P))) := by
      have hbd1 : ∀ y ∈ Icc 0 x₀,
          ‖(Q x * K x y - K x y * P y) * B y‖ + ‖K x y * Bxx y‖ ≤
            ((M_Q + M_P) * M_B + M_Bxx) * (C_K * (x - x₀) * supNormIcc x (Q - P)) := fun y hy ↦
        hcomb_bd y ⟨hy.1, hy.2.trans hx.1⟩
          (mul_nonneg (mul_nonneg hCK0 (sub_nonneg.mpr hx.1)) hS0)
          (goursatKernel_norm_le_of_eqOn hℓ hx₀.1 hx.1 hxℓ.2 hP hQ hPQ_init hCK y hy)
      calc ‖∫ y in (0 : ℝ)..x₀, (Q x * K x y - K x y * P y) * B y‖ +
              ‖∫ y in (0 : ℝ)..x₀, K x y * Bxx y‖
          ≤ (∫ y in (0 : ℝ)..x₀, ‖(Q x * K x y - K x y * P y) * B y‖) +
              ∫ y in (0 : ℝ)..x₀, ‖K x y * Bxx y‖ :=
            add_le_add (intervalIntegral.norm_integral_le_integral_norm hx₀.1)
              (intervalIntegral.norm_integral_le_integral_norm hx₀.1)
        _ = ∫ y in (0 : ℝ)..x₀, (‖(Q x * K x y - K x y * P y) * B y‖ + ‖K x y * Bxx y‖) :=
            (intervalIntegral.integral_add
              (intervalIntegrable_of_continuousOn_Icc hx₀.1
                ((hM1_c.mono (Icc_subset_Icc_right hx.1)).norm))
              (intervalIntegrable_of_continuousOn_Icc hx₀.1
                ((hM2_c.mono (Icc_subset_Icc_right hx.1)).norm))).symm
        _ ≤ ∫ _y in (0 : ℝ)..x₀, (((M_Q + M_P) * M_B + M_Bxx) *
              (C_K * (x - x₀) * supNormIcc x (Q - P))) :=
            intervalIntegral.integral_mono_on hx₀.1
              ((intervalIntegrable_of_continuousOn_Icc hx₀.1
                ((hM1_c.mono (Icc_subset_Icc_right hx.1)).norm)).add
               (intervalIntegrable_of_continuousOn_Icc hx₀.1
                ((hM2_c.mono (Icc_subset_Icc_right hx.1)).norm)))
              intervalIntegrable_const fun y hy ↦ hbd1 y hy
        _ = x₀ * (((M_Q + M_P) * M_B + M_Bxx) * (C_K * (x - x₀) * supNormIcc x (Q - P))) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    calc ‖Q x - P x‖ = ‖(((∫ y in (0 : ℝ)..x, (Q x * K x y - K x y * P y) * B y) +
            ∫ y in (0 : ℝ)..x, K x y * Bxx y) * (B x)⁻¹)‖ := by rw [hQP_eq, norm_neg]
      _ ≤ ‖(∫ y in (0 : ℝ)..x, (Q x * K x y - K x y * P y) * B y) +
            ∫ y in (0 : ℝ)..x, K x y * Bxx y‖ * ‖(B x)⁻¹‖ := Matrix.linfty_opNorm_mul _ _
      _ ≤ (‖∫ y in (0 : ℝ)..x, (Q x * K x y - K x y * P y) * B y‖ +
            ‖∫ y in (0 : ℝ)..x, K x y * Bxx y‖) * M_inv := by
            have hbi := hMinv x hxℓ
            have hnn : 0 ≤ ‖∫ y in (0 : ℝ)..x, (Q x * K x y - K x y * P y) * B y‖ +
                ‖∫ y in (0 : ℝ)..x, K x y * Bxx y‖ := by positivity
            gcongr; exact norm_add_le _ _
      _ ≤ ((‖∫ y in (0 : ℝ)..x₀, (Q x * K x y - K x y * P y) * B y‖ +
              ‖∫ y in (0 : ℝ)..x₀, K x y * Bxx y‖) +
            (‖∫ y in x₀..x, (Q x * K x y - K x y * P y) * B y‖ +
              ‖∫ y in x₀..x, K x y * Bxx y‖)) * M_inv := by
            have h_split :
                ‖∫ y in (0 : ℝ)..x, (Q x * K x y - K x y * P y) * B y‖ +
                  ‖∫ y in (0 : ℝ)..x, K x y * Bxx y‖ ≤
                (‖∫ y in (0 : ℝ)..x₀, (Q x * K x y - K x y * P y) * B y‖ +
                  ‖∫ y in (0 : ℝ)..x₀, K x y * Bxx y‖) +
                (‖∫ y in x₀..x, (Q x * K x y - K x y * P y) * B y‖ +
                  ‖∫ y in x₀..x, K x y * Bxx y‖) := by
              rw [← hsp1, ← hsp2]
              linarith [norm_add_le (∫ y in (0 : ℝ)..x₀, (Q x * K x y - K x y * P y) * B y)
                (∫ y in x₀..x, (Q x * K x y - K x y * P y) * B y),
                norm_add_le (∫ y in (0 : ℝ)..x₀, K x y * Bxx y) (∫ y in x₀..x, K x y * Bxx y)]
            exact mul_le_mul_of_nonneg_right h_split hM_inv0
      _ ≤ (x₀ * (((M_Q + M_P) * M_B + M_Bxx) * (C_K * (x - x₀) * supNormIcc x (Q - P))) +
            (x - x₀) * (((M_Q + M_P) * M_B + M_Bxx) * (C_K * supNormIcc x (Q - P)))) * M_inv := by
            exact mul_le_mul_of_nonneg_right (add_le_add hint_lo hint_hi) hM_inv0
      _ = (1 + x₀) * M_op * (x - x₀) * supNormIcc x (Q - P) := by
            simp only [M_op]; ring
      _ ≤ C_tot * (x - x₀) * supNormIcc x (Q - P) := by
            have hx₀ℓ := hx₀.2.le
            have hxx₀ : 0 ≤ x - x₀ := sub_nonneg.mpr hx.1
            dsimp only [C_tot]
            gcongr
  let ε : ℝ := min δ (1 / (2 * C_tot + 2))
  have hε_pos : 0 < ε := lt_min hδ.1 (by positivity)
  have hε_le_δ : ε ≤ δ := min_le_left _ _
  have hε_bound : C_tot * ε ≤ 1 / 2 := by
    have h1 : ε ≤ 1 / (2 * C_tot + 2) := min_le_right _ _
    calc C_tot * ε ≤ C_tot * (1 / (2 * C_tot + 2)) := mul_le_mul_of_nonneg_left h1 hC_tot0
      _ ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
  have hx₀ε_le_ℓ₁ : x₀ + ε ≤ ℓ₁ := by linarith
  have hx₀ε_le_ℓ : x₀ + ε ≤ ℓ := hx₀ε_le_ℓ₁.trans hℓ₁_le
  have hS_bd : ∀ r ∈ Icc 0 (x₀ + ε), ‖(Q - P) r‖ ≤ (1 / 2 : ℝ) * supNormIcc (x₀ + ε) (Q - P) := by
    intro r hr
    have hQP_c : ContinuousOn (Q - P) (Icc 0 (x₀ + ε)) :=
      (hQ_cont.sub hP_cont).mono (Icc_subset_Icc_right hx₀ε_le_ℓ)
    have hS0 : 0 ≤ supNormIcc (x₀ + ε) (Q - P) := supNormIcc_nonneg _ _
    rcases le_or_gt r x₀ with hrx₀ | hx₀r
    · rcases eq_or_lt_of_le hx₀.1 with hx₀_eq0 | hx₀_pos
      · have hr_eq : r = x₀ := le_antisymm hrx₀ (hx₀_eq0 ▸ hr.1)
        subst hr_eq
        have hp := hpoint r ⟨le_rfl, hx₀_eq0.symm.le.trans hℓ₁_pos.le⟩
        rw [sub_self, mul_zero, zero_mul] at hp
        simpa [Pi.sub_apply] using hp.trans (by positivity)
      · have hPQ_Icc : ∀ s ∈ Icc 0 x₀, P s = Q s :=
          EqOn.of_subset_closure hPQ_init
            (hP_cont.mono (Icc_subset_Icc_right hx₀.2.le))
            (hQ_cont.mono (Icc_subset_Icc_right hx₀.2.le))
            Ioo_subset_Icc_self (by rw [closure_Ioo hx₀_pos.ne])
        have hr_eq : Q r - P r = 0 := by rw [hPQ_Icc r ⟨hr.1, hrx₀⟩, sub_self]
        simp only [Pi.sub_apply, hr_eq, norm_zero]
        positivity
    · have hp := hpoint r ⟨hx₀r.le, hr.2.trans hx₀ε_le_ℓ₁⟩
      have hr_le : r - x₀ ≤ ε := by linarith [hr.2]
      have hmono := supNormIcc_mono hr.1 hr.2 hQP_c
      calc ‖(Q - P) r‖ ≤ C_tot * (r - x₀) * supNormIcc r (Q - P) := hp
        _ ≤ (C_tot * ε) * supNormIcc (x₀ + ε) (Q - P) := by
            gcongr
            · exact supNormIcc_nonneg _ _
        _ ≤ (1 / 2 : ℝ) * supNormIcc (x₀ + ε) (Q - P) := by gcongr
  have hS_zero : supNormIcc (x₀ + ε) (Q - P) = 0 := by
    have hle := supNormIcc_le (by linarith [hx₀.1, hε_pos]) hS_bd
    linarith [supNormIcc_nonneg (x₀ + ε) (Q - P)]
  refine ⟨ε, hε_pos, hx₀ε_le_ℓ, fun x hx ↦ ?_⟩
  have hx_mem : x ∈ Icc 0 (x₀ + ε) := ⟨hx₀.1.trans hx.1.le, hx.2.le⟩
  have hQP_c : ContinuousOn (Q - P) (Icc 0 (x₀ + ε)) :=
    (hQ_cont.sub hP_cont).mono (Icc_subset_Icc_right hx₀ε_le_ℓ)
  have hnorm0 : ‖Q x - P x‖ ≤ 0 := by
    simpa [Pi.sub_apply, hS_zero] using norm_le_supNormIcc hQP_c hx_mem
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)).symm

end NormedExtensionProofs

/-! ### 2. Public Extension Lemmas (`Lemma 3`) and Joint Non-Vacuity -/

section PublicLemma3

/-- **Lemma 3** (`\label{2.9}`, local extension of `P = Q` across `x₀`, generalized to arbitrary
`σ : ℂ` and `x₀ ∈ [0, ℓ)` with matching Neumann data): assuming `P = Q` on `(0, x₀)` (vacuous
when `x₀ = 0`), `K(x, 0) ∂_x u^k(t, 0) = 0` on `(0, x₀ + δ) × (0, T)`, matching Cauchy data at
`x = 0`, and invertible spatial data at `t = 0` or `t = T`, there exists `ε > 0` with `x₀ + ε ≤ ℓ`
such that `P = Q` on `(x₀, x₀ + ε)`. -/
theorem lemma3_extension {N : ℕ} {σ : ℂ} {T ℓ x₀ δ : ℝ}
    (hT : 0 < T) (hℓ : 0 < ℓ) (hx₀ : x₀ ∈ Ico 0 ℓ) (hδ : δ ∈ Ioo 0 (ℓ - x₀))
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC1MatrixOn ℓ P) (hQ : IsC1MatrixOn ℓ Q)
    {u uTilde : Fin N → ℝ → ℝ → (Fin N → ℂ)}
    (hu : ∀ k, IsC12On T ℓ (u k)) (huT : ∀ k, IsC12On T ℓ (uTilde k))
    (hPDE_u : ∀ k, ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, evolutionOp σ T ℓ P (u k) t x = 0)
    (hPDE_uT : ∀ k, ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, evolutionOp σ T ℓ Q (uTilde k) t x = 0)
    (hK0 : ∀ k, ∀ x ∈ Ioo 0 (x₀ + δ), ∀ t ∈ Ioo 0 T,
      goursatKernel ℓ P Q x 0 *ᵥ dx ℓ (u k) t 0 = 0)
    (hPQ_init : ∀ x ∈ Ioo 0 x₀, P x = Q x)
    (hdir : ∀ k, ∀ t ∈ Ioo 0 T, u k t 0 = uTilde k t 0)
    (hneu : ∀ k, ∀ t ∈ Ioo 0 T, dx ℓ (u k) t 0 = dx ℓ (uTilde k) t 0)
    (hdata : ((∀ x ∈ Icc 0 ℓ, (Matrix.of fun i k ↦ u k 0 x i).det ≠ 0) ∧
        (∀ k, ∀ x ∈ Ioo 0 ℓ, u k 0 x = uTilde k 0 x)) ∨
      ((∀ x ∈ Icc 0 ℓ, (Matrix.of fun i k ↦ u k T x i).det ≠ 0) ∧
        (∀ k, ∀ x ∈ Ioo 0 ℓ, u k T x = uTilde k T x))) :
    ∃ ε > 0, x₀ + ε ≤ ℓ ∧ ∀ x ∈ Ioo x₀ (x₀ + ε), P x = Q x := by
  rcases hdata with ⟨hdet0, heq0⟩ | ⟨hdetT, heqT⟩
  · exact lemma3_extension_at_time hT hℓ hx₀ hδ (left_mem_Icc.mpr hT.le) hP hQ hu huT
      hPDE_u hPDE_uT hK0 hPQ_init hdir hneu hdet0 heq0
  · exact lemma3_extension_at_time hT hℓ hx₀ hδ (right_mem_Icc.mpr hT.le) hP hQ hu huT
      hPDE_u hPDE_uT hK0 hPQ_init hdir hneu hdetT heqT

/-- Homogeneous-Neumann specialization of `lemma3_extension` for `x₀ ∈ (0, ℓ)` (statement of
`Lemma 3` with homogeneous Neumann condition `(1.6)`–`(1.7)` and arbitrary `σ : ℂ`). -/
theorem lemma3_2_9 {N : ℕ} {σ : ℂ} {T ℓ x₀ : ℝ}
    (hT : 0 < T) (hℓ : 0 < ℓ) (hx₀ : x₀ ∈ Ioo 0 ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC1MatrixOn ℓ P) (hQ : IsC1MatrixOn ℓ Q)
    {u uTilde : Fin N → ℝ → ℝ → (Fin N → ℂ)}
    (hu : ∀ k, IsC12On T ℓ (u k)) (huT : ∀ k, IsC12On T ℓ (uTilde k))
    (hPDE_u : ∀ k, ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, evolutionOp σ T ℓ P (u k) t x = 0)
    (hPDE_uT : ∀ k, ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, evolutionOp σ T ℓ Q (uTilde k) t x = 0)
    (hneu_u : ∀ k, ∀ t ∈ Ioo 0 T, dx ℓ (u k) t 0 = 0)
    (hneu_uT : ∀ k, ∀ t ∈ Ioo 0 T, dx ℓ (uTilde k) t 0 = 0)
    (hPQ_init : ∀ x ∈ Ioo 0 x₀, P x = Q x)
    (hdir : ∀ k, ∀ t ∈ Ioo 0 T, u k t 0 = uTilde k t 0)
    (hdata : ((∀ x ∈ Icc 0 ℓ, (Matrix.of fun i k ↦ u k 0 x i).det ≠ 0) ∧
        (∀ k, ∀ x ∈ Ioo 0 ℓ, u k 0 x = uTilde k 0 x)) ∨
      ((∀ x ∈ Icc 0 ℓ, (Matrix.of fun i k ↦ u k T x i).det ≠ 0) ∧
        (∀ k, ∀ x ∈ Ioo 0 ℓ, u k T x = uTilde k T x))) :
    ∃ ε > 0, x₀ + ε ≤ ℓ ∧ ∀ x ∈ Ioo x₀ (x₀ + ε), P x = Q x :=
  lemma3_extension hT hℓ ⟨hx₀.1.le, hx₀.2⟩
    ⟨half_pos (sub_pos.mpr hx₀.2), half_lt_self (sub_pos.mpr hx₀.2)⟩ hP hQ hu huT hPDE_u hPDE_uT
    (fun k _ _ t ht ↦ by rw [hneu_u k t ht, Matrix.mulVec_zero]) hPQ_init hdir
    (fun k t ht ↦ by rw [hneu_u k t ht, hneu_uT k t ht]) hdata

/-- Joint non-vacuity witness for `lemma3_extension` with nonzero potentials `P = Q = 1` and
nonzero solution `u(t, x) = exp(-t)`. -/
theorem lemma3_extension_nonvacuous :
    ∃ (N : ℕ) (σ : ℂ) (T ℓ x₀ δ : ℝ) (_ : σ ≠ 0) (_ : 0 < T) (_ : 0 < ℓ) (_ : x₀ ∈ Ico 0 ℓ)
      (_ : δ ∈ Ioo 0 (ℓ - x₀)) (P Q : ℝ → Matrix (Fin N) (Fin N) ℂ)
      (_ : IsC1MatrixOn ℓ P) (_ : IsC1MatrixOn ℓ Q) (u uTilde : Fin N → ℝ → ℝ → (Fin N → ℂ))
      (_ : ∀ k, IsC12On T ℓ (u k)) (_ : ∀ k, IsC12On T ℓ (uTilde k)),
      P 0 ≠ 0 ∧ (∃ k : Fin N, u k 0 0 ≠ 0) ∧
      (∀ k, ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, evolutionOp σ T ℓ P (u k) t x = 0) ∧
      (∀ k, ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, evolutionOp σ T ℓ Q (uTilde k) t x = 0) ∧
      (∀ k, ∀ x ∈ Ioo 0 (x₀ + δ), ∀ t ∈ Ioo 0 T,
        goursatKernel ℓ P Q x 0 *ᵥ dx ℓ (u k) t 0 = 0) ∧
      (∀ x ∈ Ioo 0 x₀, P x = Q x) ∧
      (∀ k, ∀ t ∈ Ioo 0 T, u k t 0 = uTilde k t 0) ∧
      (∀ k, ∀ t ∈ Ioo 0 T, dx ℓ (u k) t 0 = dx ℓ (uTilde k) t 0) ∧
      (∀ x ∈ Icc 0 ℓ, (Matrix.of fun i k ↦ u k 0 x i).det ≠ 0) ∧
      (∀ k, ∀ x ∈ Ioo 0 ℓ, u k 0 x = uTilde k 0 x) := by
  let P : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
  let u1 : ℝ → ℝ → (Fin 1 → ℂ) := fun t _ _ ↦ (Real.exp (-t) : ℂ)
  have hP : IsC1MatrixOn 1 P := (isC1MatrixOn_def 1 P).mpr fun _ _ ↦ contDiffOn_const
  have hexp_d : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ (Real.exp (-τ) : ℂ)) (-(Real.exp (-t) : ℂ)) t :=
    fun t ↦ by
      have hr : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
        simpa using HasDerivAt.exp (hasDerivAt_id t).neg
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr).congr_deriv (by simp)
  have hexp_c : Continuous (fun p : ℝ × ℝ ↦ (Real.exp (-p.1) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_fst.neg)
  have hdx0_scalar : ∀ t x : ℝ, dx 1 (fun τ _ ↦ (Real.exp (-τ) : ℂ)) t x = 0 := fun t x ↦ by
    rw [dx_def]
    exact congrFun (derivWithin_const _ _) x
  have hdxx0_scalar : ∀ t x : ℝ, dxx 1 (fun τ _ ↦ (Real.exp (-τ) : ℂ)) t x = 0 := fun t x ↦ by
    rw [dxx_def]
    exact (derivWithin_congr (fun y _ ↦ hdx0_scalar t y) (hdx0_scalar t x)).trans
      (congrFun (derivWithin_const _ _) x)
  have hu0 : IsC12On 1 1 (fun t _ ↦ (Real.exp (-t) : ℂ)) := by
    have hdt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ,
        dt 1 (fun τ _ ↦ (Real.exp (-τ) : ℂ)) t x = -(Real.exp (-t) : ℂ) := fun t ht _ ↦ by
      rw [dt_def]
      exact (hexp_d t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos t ht)
    refine isC12On_iff.mpr
      ⟨hexp_c.continuousOn, fun _ _ t _ ↦ (hexp_d t).differentiableAt.differentiableWithinAt,
      fun _ _ ↦ differentiableOn_const _,
      fun t _ ↦ (differentiableOn_const (0 : ℂ)).congr (fun x _ ↦ hdx0_scalar t x),
      hexp_c.neg.continuousOn.congr fun p hp ↦ hdt p.1 hp.1 p.2,
      (continuousOn_const (c := (0 : ℂ))).congr (fun p _ ↦ hdx0_scalar p.1 p.2),
      (continuousOn_const (c := (0 : ℂ))).congr (fun p _ ↦ hdxx0_scalar p.1 p.2)⟩
  have hu1 : IsC12On 1 1 u1 := isC12On_pi_iff.mpr fun _ ↦ hu0
  have hPDE1 : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ioo (0 : ℝ) 1,
      evolutionOp (1 : ℂ) 1 1 P u1 t x = 0 := by
    intro t ht x hx
    have htI := Ioo_subset_Icc_self ht
    have hxI := Ioo_subset_Icc_self hx
    have hdt_u : dt 1 u1 t x = -u1 t x := by
      ext i
      rw [IsC12On.dt_apply (fun _ ↦ hu0) htI hxI i, dt_def]
      exact (hexp_d t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos t htI)
    have hdxx_u : dxx 1 u1 t x = 0 := by
      ext i
      rw [IsC12On.dxx_apply (fun _ ↦ hu0) htI hxI i]
      exact hdxx0_scalar t x
    rw [evolutionOp_def, hdt_u, hdxx_u, one_smul]
    simp only [P, Matrix.one_mulVec, sub_zero, neg_add_cancel]
  refine ⟨1, 1, 1, 1, (1 / 2 : ℝ), (1 / 4 : ℝ), one_ne_zero, one_pos, one_pos,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, P, P, hP, hP, fun _ ↦ u1, fun _ ↦ u1,
    fun _ ↦ hu1, fun _ ↦ hu1, ?_, ?_, fun _ ↦ hPDE1, fun _ ↦ hPDE1, ?_, fun _ _ ↦ rfl,
    fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, ?_, fun _ _ _ ↦ rfl⟩
  · intro h
    have h0 := congrFun (congrFun h 0) 0
    simp [P] at h0
  · exact ⟨0, fun h ↦ by have h0 := congrFun h 0; simp [u1] at h0⟩
  · intro _ x _ t ht
    have hdx0 : dx 1 u1 t 0 = 0 := by
      ext i
      rw [IsC12On.dx_apply (fun _ ↦ hu0) (Ioo_subset_Icc_self ht) ⟨le_rfl, zero_le_one⟩ i]
      exact hdx0_scalar t 0
    rw [hdx0, Matrix.mulVec_zero]
  · intro x _
    simp [u1]

end PublicLemma3

end Papers.arxiv_2407_12205
