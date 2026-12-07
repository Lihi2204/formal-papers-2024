module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Diakonikolas, "A Block Coordinate
   and Variance-Reduced Method for Generalized Variational Inequalities of Minty Type",
   arXiv:2411.00979v2, https://arxiv.org/abs/2411.00979. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00979.MainTheoremErrorBound
public import Papers.arxiv_2411_00979.MainTheoremSetup

import PaperLib.Optimization.FirstOrder.BregmanMartingale
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Semicontinuity.Basic
import Papers.arxiv_2411_00979.ConvergenceCaseOne

/-!
# Theorem 1 Case 2 (`arXiv:2411.00979`)

Formalizes Theorem 1 Case 2 (`γ = 0`) for arbitrary dual norm pairs
`TauCeti.IsDualNormPair pNorm qNorm` with exact constant `2` under the exact step-size condition
`(75 / 2) * Lval ^ 2 * a i ^ 2 - 1 / 4 ≤ 0` in both non-compact random-`x` form
(`integral_gmviGap_remAvgX_random_le`) and compact supremum form
(`integral_supGmviGap_remAvgX_le`) without requiring `DifferentiableAt` at boundary points of
`domG` (`hdiff_x₀` + proximal interior preservation `hdiff_prox`).

The proof combines the `3`-factor variance recurrence (`C_err = 3`, `c₂ = 3`), the `4`-factor
centered-sample bound (`c₁ = 4`), ghost step `η = 1`, and the exact geometric decay
`(1 + q_j / 5) * (1 - q_j / 2) ≤ 1 - 3 * q_j / 10` (ratio `10 / (3 * q_j)` via
`sum_step_decay_sharp_le`), giving `(10 / 3) * (3 + (1 / 2) * 12) = 30 < 75 / 2`.

## Main declarations

- `sum_step_decay_var_le`, `caseTwo_compact_dual_of`: sharp variance-decay cancellation and
  compact supremum Case 2 reduction.
- `integral_gmviGap_remAvgX_random_le`: Theorem 1 Case 2 in non-compact random-`x` form.
- `integral_supGmviGap_remAvgX_le`: Theorem 1 Case 2 in compact supremum form.

## Source correspondence (`arXiv:2411.00979v2`)

- Theorem 1 Case 2 non-compact random-`x` (`main.tex:538–541`):
  `integral_gmviGap_remAvgX_random_le`.
- Theorem 1 Case 2 compact `sup` (`main.tex:428–432, 462–477, 525–544`):
  `integral_supGmviGap_remAvgX_le`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2411_00979

section ThreeFifthsErrorBoundAndCaseTwo

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section

variable {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m] {p q : Fin m → ℝ}
  {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')
  {domG : Set E} {F : E → E} {Fcomp : Fin m → E → E} {pNorm qNorm g ψ : E → ℝ} {x₀ : E}

include hs

private lemma sum_integral_qNorm_remMartingaleInc_sq_le
    (hd : TauCeti.IsDualNormPair pNorm qNorm) (hp_pos : ∀ j, 0 < p j) (hq_pos : ∀ j, 0 < q j)
    {a : ℕ → ℝ} (ha0 : a 0 = 0) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hcs : DualCsHyp μ ℱ domG F Fcomp qNorm g ψ x₀ p a J J' c₁)
    (hvar : DualVarHyp μ domG Fcomp qNorm g ψ x₀ p q a J J' c₂) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, ∫ ω, qNorm (remMartingaleInc domG F Fcomp g ψ x₀ p a J J' i ω) ^ 2 ∂μ ≤
      ∑ i ∈ Finset.Icc 1 k, ((c₁ * c₂) * a i ^ 2) *
        varDecayInner μ domG Fcomp qNorm g ψ x₀ p q a J J' i := by
  have := hs.isProbabilityMeasure
  let X := remX domG Fcomp g ψ x₀ p a J J'; let FT := remFtildeEntry domG Fcomp g ψ x₀ p a J J'
  have hterm (r : ℕ) (hr : 1 ≤ r) : ∫ ω, qNorm (remMartingaleInc domG F Fcomp g ψ x₀ p a J J'
      (r + 1) ω) ^ 2 ∂μ ≤ ((c₁ * c₂) * a r ^ 2) * varDecayInner μ domG Fcomp qNorm g ψ x₀ p q a J
      J' r := by
    rw [show (fun ω ↦ qNorm (remMartingaleInc domG F Fcomp g ψ x₀ p a J J' (r + 1) ω) ^ 2) =
        fun ω ↦ a r ^ 2 * qNorm (remCenteredSample F Fcomp p (X r ω) (fun j ↦ FT (r - 1) j ω)
          (J (r + 1) ω)) ^ 2 from funext fun ω ↦ by rw [remMartingaleInc_apply, ite_eq_right
          (fun h ↦ absurd h (Nat.succ_ne_zero r)), Nat.add_sub_cancel, show r + 1 - 2 = r - 1 by
          omega, hd.smul_right, mul_pow, sq_abs], integral_const_mul]
    have hv : ∑ j : Fin m, (p j)⁻¹ * ∫ ω, qNorm (Fcomp j (X r ω) - FT (r - 1) j ω) ^ 2 ∂μ ≤
        c₂ * varDecayInner μ domG Fcomp qNorm g ψ x₀ p q a J J' r := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦
        (mul_le_mul_of_nonneg_left (hvar r hr j) (inv_nonneg.mpr (hp_pos j).le)).trans_eq (by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i' _ ↦ by simp only [div_eq_mul_inv, mul_inv]; ring)
    exact (mul_le_mul_of_nonneg_left ((hcs r hr (fun j ↦ sm_preStep hs domG Fcomp g ψ x₀ a r
      (fun u ft ↦ qNorm (remCenteredSample F Fcomp p u ft j) ^ 2)) (fun j ↦ int_preStep hs domG
      Fcomp g ψ x₀ a r (fun u ft ↦ qNorm (remCenteredSample F Fcomp p u ft j) ^ 2))
      (fun j ↦ int_preStep hs domG Fcomp g ψ x₀ a r (fun u ft ↦ qNorm (Fcomp j u - ft j) ^ 2))
      ).trans (mul_le_mul_of_nonneg_left hv hc₁)) (sq_nonneg _)).trans_eq (by ring)
  rcases k with _ | n; · simp
  have hs_eq : Finset.Icc 1 (n + 1) = insert 1 ((Finset.Icc 1 n).image (· + 1)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]; constructor <;>
      [rintro ⟨h1, h2⟩; rintro (rfl | ⟨a, ⟨h1, h2⟩, rfl⟩)] <;>
      [exact (eq_or_lt_of_le h1).imp (·.symm) fun _ ↦ ⟨i - 1, ⟨by omega, by omega⟩, by omega⟩;
       omega; omega]
  nth_rw 1 [hs_eq]; rw [Finset.sum_insert (by simp only [Finset.mem_image, Finset.mem_Icc]; omega),
    show ∫ ω, qNorm (remMartingaleInc domG F Fcomp g ψ x₀ p a J J' 1 ω) ^ 2 ∂μ = 0 by
      simp [remMartingaleInc_apply, ha0, hd.map_zero_right],
    zero_add, Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]
  exact (Finset.sum_le_sum fun r hr ↦ hterm r (Finset.mem_Icc.mp hr).1).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.le_succ n))
      fun i _ _ ↦ mul_nonneg (mul_nonneg (mul_nonneg hc₁ hc₂) (sq_nonneg _)) (Finset.sum_nonneg
        fun j _ ↦ Finset.sum_nonneg fun i' _ ↦ mul_nonneg (div_nonneg (pow_nonneg (by
          linarith [q_le_one hs j]) _) (mul_nonneg (hp_pos j).le (hq_pos j).le))
          (integral_nonneg fun _ ↦ sq_nonneg _)))

omit mΩ hs in private lemma sum_Icc_Icc_comm_loc {k : ℕ} (f : ℕ → ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 k, ∑ i' ∈ Finset.Icc 1 i, f i i' =
      ∑ i' ∈ Finset.Icc 1 k, ∑ i ∈ Finset.Icc i' k, f i i' := by
  have h1 (i) (hi : i ∈ Finset.Icc 1 k) : ∑ i' ∈ Finset.Icc 1 i, f i i' = ∑ i' ∈ Finset.Icc 1 k,
      if i' ≤ i then f i i' else 0 := by rw [← Finset.sum_filter]; congr 1; ext i'; simp only
        [Finset.mem_filter, Finset.mem_Icc]; have := (Finset.mem_Icc.mp hi).2; omega
  have h2 (i') (hi' : i' ∈ Finset.Icc 1 k) : ∑ i ∈ Finset.Icc i' k, f i i' = ∑ i ∈ Finset.Icc 1 k,
      if i' ≤ i then f i i' else 0 := by rw [← Finset.sum_filter]; congr 1; ext i; simp only
        [Finset.mem_filter, Finset.mem_Icc]; have := (Finset.mem_Icc.mp hi').1; omega
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]; exact Finset.sum_congr rfl fun i' hi' ↦
    (h2 i' hi').symm

omit F in lemma sum_step_decay_var_le {γ Lval : ℝ} (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ domG)
    (hp_pos : ∀ j, 0 < p j) (hq_pos : ∀ j, 0 < q j)
    (hlpq : IsLpqBound domG pNorm qNorm Fcomp p q Lval) {a : ℕ → ℝ} (ha_nn : ∀ r, 0 ≤ a r)
    (hex : ∀ zPt A, 0 ≤ A → ∃ u ∈ domG, IsMinOn (remProxObj g ψ x₀ zPt A) domG u) {k : ℕ}
    (hstep_growth : ∀ j : Fin m, ∀ i, 2 ≤ i → i ≤ k →
      a i ^ 2 / (remA a i * γ + 1) ≤ (1 + q j / 5) * (a (i - 1) ^ 2 / (remA a (i - 1) * γ + 1)))
    {C : ℝ} (hC : 0 ≤ C) (hstep_Lpq : ∀ i ∈ Finset.Icc 1 k,
      ((10 / 3 : ℝ) * C) * Lval ^ 2 * a i ^ 2 / (remA a i * γ + 1) ≤
        (remA a (i - 1) * γ + 1) / 4) :
    (∑ i ∈ Finset.Icc 1 k, (C * a i ^ 2 / (remA a i * γ + 1)) *
        varDecayInner μ domG Fcomp qNorm g ψ x₀ p q a J J' i) -
      (∑ i ∈ Finset.Icc 1 k, ((remA a (i - 1) * γ + 1) / 4) *
        stepNormSqTerm μ domG Fcomp pNorm g ψ x₀ p a J J' i) ≤ 0 := by
  have := hs.isProbabilityMeasure; let X := remX domG Fcomp g ψ x₀ p a J J'
  let D : Fin m → ℕ → ℝ := fun j i' ↦
    ∫ ω, qNorm (Fcomp j (X i' ω) - Fcomp j (X (i' - 1) ω)) ^ 2 ∂μ
  have hswap : ∑ i ∈ Finset.Icc 1 k, (C * a i ^ 2 / (remA a i * γ + 1)) * varDecayInner μ domG
        Fcomp qNorm g ψ x₀ p q a J J' i = ∑ i' ∈ Finset.Icc 1 k, ∑ j : Fin m, (1 / (p j * q j)) *
        D j i' * ∑ i ∈ Finset.Icc i' k, (C * a i ^ 2 / (remA a i * γ + 1)) * (1 - q j / 2) ^ (i -
        i') := by
    have hrhs : ∀ i ∈ Finset.Icc 1 k, (C * a i ^ 2 / (remA a i * γ + 1)) *
        varDecayInner μ domG Fcomp qNorm g ψ x₀ p q a J J' i = ∑ i' ∈ Finset.Icc 1 i,
        ∑ j : Fin m, (1 / (p j * q j)) * D j i' * ((C * a i ^ 2 / (remA a i * γ + 1)) *
          (1 - q j / 2) ^ (i - i')) := fun i _ ↦ by
      rw [varDecayInner_apply, Finset.mul_sum, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i' _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [D, X]; ring
    rw [Finset.sum_congr rfl hrhs, sum_Icc_Icc_comm_loc]
    exact Finset.sum_congr rfl fun i' _ ↦ by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum ..).symm
  have hvar_le : ∑ i ∈ Finset.Icc 1 k, (C * a i ^ 2 / (remA a i * γ + 1)) * varDecayInner μ domG
        Fcomp qNorm g ψ x₀ p q a J J' i ≤ ∑ i' ∈ Finset.Icc 1 k, (((10 / 3 : ℝ) * C) * Lval ^ 2 *
        a i' ^ 2 / (remA a i' * γ + 1)) * stepNormSqTerm μ domG Fcomp pNorm g ψ x₀ p a J J' i' := by
    rw [hswap]; refine Finset.sum_le_sum fun i' hi' ↦ ?_
    have hi'1 := (Finset.mem_Icc.mp hi').1; have hi'k := (Finset.mem_Icc.mp hi').2
    have hdenom_pos : 0 < remA a i' * γ + 1 := by have := remA_nonneg ha_nn i'; nlinarith
    have hstep1 : ∑ j : Fin m, (1 / (p j * q j)) * D j i' * ∑ i ∈ Finset.Icc i' k, (C * a i ^ 2 /
        (remA a i * γ + 1)) * (1 - q j / 2) ^ (i - i') ≤ (((10 / 3 : ℝ) * C) * a i' ^ 2 /
        (remA a i' * γ + 1)) * ∑ j : Fin m, (p j * q j ^ 2)⁻¹ * D j i' := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have hm := mul_le_mul_of_nonneg_left (sum_step_decay_sharp_le hγ (hq_pos j) (q_le_one hs j)
        ha_nn hi'1 hi'k (hstep_growth j)) hC
      rw [Finset.mul_sum] at hm
      have hterm_eq : ∑ i ∈ Finset.Icc i' k, C * a i ^ 2 / (remA a i * γ + 1) *
          (1 - q j / 2) ^ (i - i') =
          ∑ i ∈ Finset.Icc i' k, C * (a i ^ 2 / (remA a i * γ + 1) *
            (1 - q j / 2) ^ (i - i')) := Finset.sum_congr rfl fun i _ ↦ by ring
      have hrhs_eq : C * ((10 / (3 * q j)) * (a i' ^ 2 / (remA a i' * γ + 1))) =
          ((10 / 3 : ℝ) * C * a i' ^ 2 / (remA a i' * γ + 1)) * (q j)⁻¹ := by
        field_simp [(hq_pos j).ne', hdenom_pos.ne']
      have hbd := hterm_eq.symm ▸ (hm.trans_eq hrhs_eq)
      refine (mul_le_mul_of_nonneg_left hbd (mul_nonneg (div_nonneg zero_le_one (mul_nonneg
        (hp_pos j).le (hq_pos j).le)) (integral_nonneg fun _ ↦ sq_nonneg _))).trans_eq ?_
      dsimp only [D]; field_simp [(hp_pos j).ne', (hq_pos j).ne', hdenom_pos.ne']
    have hD_int (j : Fin m) := int_pairX hs domG Fcomp g ψ x₀ a i' i' (i' - 1) le_rfl (by omega)
      fun u v ↦ (p j * q j ^ 2)⁻¹ * qNorm (Fcomp j u - Fcomp j v) ^ 2
    have hL_le : ∑ j : Fin m, (p j * q j ^ 2)⁻¹ * D j i' ≤
        Lval ^ 2 * stepNormSqTerm μ domG Fcomp pNorm g ψ x₀ p a J J' i' := by
      have h_sum_eq : ∑ j : Fin m, (p j * q j ^ 2)⁻¹ * D j i' = ∫ ω, ∑ j : Fin m, (p j *
          q j ^ 2)⁻¹ * qNorm (Fcomp j (X i' ω) - Fcomp j (X (i' - 1) ω)) ^ 2 ∂μ := by
        rw [integral_finsetSum Finset.univ fun j _ ↦ hD_int j]
        exact Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm
      rw [h_sum_eq, stepNormSqTerm_apply, ← integral_const_mul]
      exact integral_mono (integrable_finsetSum Finset.univ fun j _ ↦ hD_int j) (int_pairX hs
        domG Fcomp g ψ x₀ a i' i' (i' - 1) le_rfl (by omega) fun u v ↦ Lval ^ 2 * pNorm (u - v) ^
        2) fun ω ↦ (isLpqBound_iff.mp hlpq).2 _ (remX_mem_domG Fcomp hx₀ p ha_nn hex J J' i' ω) _
        (remX_mem_domG Fcomp hx₀ p ha_nn hex J J' (i' - 1) ω)
    exact hstep1.trans ((mul_le_mul_of_nonneg_left hL_le (div_nonneg (mul_nonneg
      (mul_nonneg (by norm_num) hC) (sq_nonneg _)) hdenom_pos.le)).trans_eq (by ring))
  have hcancel : ∑ i ∈ Finset.Icc 1 k, (((10 / 3 : ℝ) * C) * Lval ^ 2 * a i ^ 2 /
        (remA a i * γ + 1)) * stepNormSqTerm μ domG Fcomp pNorm g ψ x₀ p a J J' i -
        ∑ i ∈ Finset.Icc 1 k, ((remA a (i - 1) * γ + 1) / 4) *
        stepNormSqTerm μ domG Fcomp pNorm g ψ x₀ p a J J' i ≤ 0 := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_nonpos fun i hi ↦ ?_
    rw [← sub_mul]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hstep_Lpq i hi])
      (integral_nonneg fun _ ↦ sq_nonneg _)
  linarith

section

variable [CompleteSpace E] {Lval : ℝ} (hsum : IsFiniteSumDecomp domG F Fcomp)
  (hx₀ : x₀ ∈ domG) (hdiff_x₀ : DifferentiableAt ℝ ψ x₀)
  (hdiff_prox : ∀ y ∈ domG, DifferentiableAt ℝ ψ y → ∀ v : E, ∀ w ∈ domG,
    IsMinOn (Optimization.bregmanProxObj ψ (innerSL ℝ v) 1 y) domG w → DifferentiableAt ℝ ψ w)
  (hex : ∀ zPt A, 0 ≤ A → ∃ u ∈ domG, IsMinOn (remProxObj g ψ x₀ zPt A) domG u)
  (hex_ghost : ∀ y ∈ domG, DifferentiableAt ℝ ψ y → ∀ v : E,
    ∃ u ∈ domG, IsMinOn (Optimization.bregmanProxObj ψ (innerSL ℝ v) 1 y) domG u)
  (hp_pos : ∀ j, 0 < p j) (hq_pos : ∀ j, 0 < q j) {a : ℕ → ℝ} (ha0 : a 0 = 0)
  (ha_nn : ∀ r, 0 ≤ a r) {k : ℕ} (hk : 1 ≤ k) (ha_pos : ∀ i ∈ Finset.Icc 1 k, 0 < a i)
  (hstep_growth : ∀ j : Fin m, ∀ i, 2 ≤ i → i ≤ k → a i ^ 2 ≤ (1 + q j / 5) * a (i - 1) ^ 2)

include hsum hx₀ hdiff_x₀ hdiff_prox hex hex_ghost hp_pos hq_pos ha0 ha_nn hk ha_pos hstep_growth

private lemma caseTwo_random_core (hd : TauCeti.IsDualNormPair pNorm qNorm)
    (hpsi_sc : TauCeti.IsStronglyConvexWrt domG pNorm 1 ψ)
    (hlpq : IsLpqBound domG pNorm qNorm Fcomp p q Lval) (x : Ω → E)
    (hx_mem : ∀ ω, x ω ∈ domG) (hx_int : Integrable x μ)
    (hx_D : Integrable (fun ω ↦ bregmanDivergence ψ (x ω) x₀) μ)
    (hx_pSq : Integrable (fun ω ↦ pNorm (x ω - remX domG Fcomp g ψ x₀ p a J J' k ω) ^ 2) μ)
    (G : Ω → ℝ) (hG_int : Integrable G μ)
    (hG_pw : ∀ ω, remA a k * G ω ≤
      (∑ i ∈ Finset.Icc 1 k, remErr domG F Fcomp pNorm g ψ 0 x₀ p a J J' x i ω) +
        bregmanDivergence ψ (x ω) x₀ -
        (1 / 2 : ℝ) * pNorm (x ω - remX domG Fcomp g ψ x₀ p a J J' k ω) ^ 2)
    {η C_err c₁ c₂ : ℝ} (hη : 0 < η) (hCerr : 0 ≤ C_err) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hErr_bound : Integrable x μ →
      Integrable (fun ω ↦ pNorm (x ω - remX domG Fcomp g ψ x₀ p a J J' k ω) ^ 2) μ →
      ∑ i ∈ Finset.Icc 1 k, ∫ ω, remErr domG F Fcomp pNorm g ψ 0 x₀ p a J J' x i ω ∂μ ≤
        errBoundZeroRHS μ domG F Fcomp pNorm qNorm g ψ x₀ p q a J J' x k C_err)
    (hcs : DualCsHyp μ ℱ domG F Fcomp qNorm g ψ x₀ p a J J' c₁)
    (hvar : DualVarHyp μ domG Fcomp qNorm g ψ x₀ p q a J J' c₂)
    (hstep_Lpq : ∀ i ∈ Finset.Icc 1 k,
      ((10 / 3 : ℝ) * (C_err + (η / 2) * (c₁ * c₂))) * Lval ^ 2 * a i ^ 2 - 1 / 4 ≤ 0) :
    ∫ ω, G ω ∂μ ≤ (1 + η⁻¹) * (∫ ω, bregmanDivergence ψ (x ω) x₀ ∂μ) / remA a k := by
  have := hs.isProbabilityMeasure; have hAk := remA_pos_of_Icc ha_nn hk ha_pos
  have herr_int : ∀ i ∈ Finset.Icc 1 k, Integrable (fun ω ↦ remErr domG F Fcomp pNorm g ψ 0 x₀ p a
    J J' x i ω) μ := fun i _ ↦ int_remErr hs domG F Fcomp pNorm g ψ 0 x₀ a hx_int i
  have hsum_err_int := integrable_finsetSum (Finset.Icc 1 k) herr_int
  have hmono_int := integral_mono (hG_int.const_mul (remA a k)) ((hsum_err_int.add hx_D).sub
    (hx_pSq.const_mul (1 / 2 : ℝ))) fun ω ↦ by
      simpa only [Pi.sub_def, Pi.add_apply] using hG_pw ω
  have hs1 := integral_sub (hsum_err_int.add hx_D) (hx_pSq.const_mul (1 / 2 : ℝ))
  have hs2 := integral_add hsum_err_int hx_D
  simp only [Pi.sub_def, Pi.add_apply] at hs1 hs2 hmono_int
  rw [integral_const_mul, hs1, hs2, integral_finsetSum _ herr_int, integral_const_mul] at hmono_int
  have herr_le := hErr_bound hx_int hx_pSq; rw [errBoundZeroRHS_apply] at herr_le
  obtain ⟨w, hw1, hw_meas, hw_L2, hw_mem, hw_diff, hw_min⟩ :=
    exists_remGhostSeq hs (F := F) (Fcomp := Fcomp) (g := g) hx₀ hdiff_x₀ hdiff_prox hex_ghost a η
  have hmart_le : ∑ i ∈ Finset.Icc 1 k, ∫ ω, ⟪remMartingaleInc domG F Fcomp g ψ x₀ p a J J' i ω,
        x ω⟫_ℝ ∂μ ≤ η⁻¹ * ∫ ω, bregmanDivergence ψ (x ω) x₀ ∂μ + (η / 2) * ∑ i ∈ Finset.Icc 1 k,
        ∫ ω, qNorm (remMartingaleInc domG F Fcomp g ψ x₀ p a J J' i ω) ^ 2 ∂μ := by
    rw [← integral_finsetSum (Finset.Icc 1 k) fun i hi ↦ int_inner_histMid hs _ x _
      (remMartingaleInc_factor domG F Fcomp g ψ x₀ p a J J' (Finset.mem_Icc.mp
        hi).1).choose_spec hx_int]
    exact integral_sum_inner_remMartingaleInc_le hs hsum hd hpsi_sc hx₀ hp_pos ha_nn hex hη w x
      k hw1 (fun i _ ↦ hw_meas i) (fun i _ ↦ hw_L2 i) hx_mem hx_int (fun i _ _ ω ↦ hw_mem i ω)
      (fun i _ _ ω ↦ hw_diff i ω) (fun i hi ω ↦ hw_min i (Finset.mem_Icc.mp hi).1 ω) hx_D
  have hcomb_eb : (η / 2) * ∑ i ∈ Finset.Icc 1 k, ∫ ω, qNorm (remMartingaleInc domG F Fcomp g ψ
      x₀ p a J J' i ω) ^ 2 ∂μ ≤ ∑ i ∈ Finset.Icc 1 k, ((η / 2) * (c₁ * c₂) * a i ^ 2) *
      varDecayInner μ domG Fcomp qNorm g ψ x₀ p q a J J' i :=
    (mul_le_mul_of_nonneg_left (sum_integral_qNorm_remMartingaleInc_sq_le hs hd hp_pos hq_pos ha0
      hc₁ hc₂ hcs hvar k) (half_pos hη).le).trans_eq <| (Finset.mul_sum ..).trans
      (Finset.sum_congr rfl fun i _ ↦ by ring)
  have hvar_zero := sum_step_decay_var_le hs (γ := 0) le_rfl hx₀ hp_pos hq_pos hlpq ha_nn hex
    (fun j i hi1 hi2 ↦ by simpa only [mul_zero, zero_add, div_one] using hstep_growth j i hi1 hi2)
    (C := C_err + (η / 2) * (c₁ * c₂)) (add_nonneg hCerr (mul_nonneg (half_pos hη).le
      (mul_nonneg hc₁ hc₂))) (fun i hi ↦ by
      simpa only [mul_zero, zero_add, div_one] using sub_nonpos.mp (hstep_Lpq i hi))
  simp only [mul_zero, zero_add, div_one] at hvar_zero
  have hsum_add : (∑ i ∈ Finset.Icc 1 k, (C_err * a i ^ 2) * varDecayInner μ domG Fcomp qNorm g ψ
        x₀ p q a J J' i) + (∑ i ∈ Finset.Icc 1 k, ((η / 2) * (c₁ * c₂) * a i ^ 2) *
        varDecayInner μ domG Fcomp qNorm g ψ x₀ p q a J J' i) = ∑ i ∈ Finset.Icc 1 k, ((C_err +
        (η / 2) * (c₁ * c₂)) * a i ^ 2) * varDecayInner μ domG Fcomp qNorm g ψ x₀ p q a J J' i :=
    (Finset.sum_add_distrib ..).symm.trans (Finset.sum_congr rfl fun i _ ↦ by ring)
  have hp_nn : 0 ≤ ∫ ω, pNorm (x ω - remX domG Fcomp g ψ x₀ p a J J' k ω) ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _; rw [le_div_iff₀ hAk]; nlinarith

private lemma caseTwo_dual_random_of (hd : TauCeti.IsDualNormPair pNorm qNorm)
    (hpsi_sc : TauCeti.IsStronglyConvexWrt domG pNorm 1 ψ)
    (hlpq : IsLpqBound domG pNorm qNorm Fcomp p q Lval) (x : Ω → E) (hx_mem : ∀ ω, x ω ∈ domG)
    (hx_int : Integrable x μ) (hx_D : Integrable (fun ω ↦ bregmanDivergence ψ (x ω) x₀) μ)
    (hx_pSq : Integrable (fun ω ↦ pNorm (x ω - remX domG Fcomp g ψ x₀ p a J J' k ω) ^ 2) μ)
    (G : Ω → ℝ) (hG_int : Integrable G μ) (hG_pw : ∀ ω, remA a k * G ω ≤
      (∑ i ∈ Finset.Icc 1 k, remErr domG F Fcomp pNorm g ψ 0 x₀ p a J J' x i ω) +
        bregmanDivergence ψ (x ω) x₀ -
        (1 / 2 : ℝ) * pNorm (x ω - remX domG Fcomp g ψ x₀ p a J J' k ω) ^ 2)
    (hstep_Lpq : ∀ i ∈ Finset.Icc 1 k, (75 / 2 : ℝ) * Lval ^ 2 * a i ^ 2 - 1 / 4 ≤ 0) :
    ∫ ω, G ω ∂μ ≤ 2 * (∫ ω, bregmanDivergence ψ (x ω) x₀ ∂μ) / remA a k := by
  have := hs.isProbabilityMeasure
  exact (caseTwo_random_core hs hsum hx₀ hdiff_x₀ hdiff_prox hex hex_ghost hp_pos hq_pos ha0 ha_nn
    hk ha_pos hstep_growth hd hpsi_sc hlpq x hx_mem hx_int hx_D hx_pSq G hG_int hG_pw (C_err := 3)
    (c₁ := 4) (c₂ := 3) one_pos (by norm_num) (by norm_num) (by norm_num) (fun hx_i hx_p ↦
      sum_integral_remErr_zero_three_le hs hsum hd hx₀ hp_pos hq_pos ha0 ha_nn hex hk
        (fun i hi ↦ (ha_pos i hi).ne') hx_i hx_p)
    (fun r _ hsm hq_i hu_i ↦ integral_qNorm_remCenteredSample_sq_le_four (ℱ.le (r + 1))
      ((hs.measurable_J (r + 1)).mono (ℱp.le (r + 1)) le_rfl) (hs.indep_J (r + 1)) hp_pos
      (hs.law_J (r + 1)) hsum hd (fun ω ↦ remX_mem_domG Fcomp hx₀ p ha_nn hex J J' r ω) hsm
      hq_i hu_i) (fun r hr j ↦ integral_qNorm_sub_remFtildeEntry_sq_le_three hs domG Fcomp g ψ
        x₀ a hd hr (hq_pos j)) fun i hi ↦ by
      have : 0 ≤ Lval ^ 2 * a i ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith [hstep_Lpq i hi]).trans_eq (by norm_num)

end

end

omit mΩ in private lemma remAvgX_pw_gap_le {m : ℕ} (domG : Set E) (F : E → E)
    (Fcomp : Fin m → E → E) {pNorm g ψ : E → ℝ} (hp_neg : ∀ v, pNorm (-v) = pNorm v)
    (hmono : GameTheory.IsMonotoneOperatorOn domG F) (hg_conv : ConvexOn ℝ domG g)
    (hpsi_sc : TauCeti.IsStronglyConvexWrt domG pNorm 1 ψ) {x₀ : E} (hx₀ : x₀ ∈ domG)
    (hψ_diff0 : DifferentiableAt ℝ ψ x₀) (p : Fin m → ℝ) {a : ℕ → ℝ} (ha_nn : ∀ r, 0 ≤ a r)
    {k : ℕ} (hk : 1 ≤ k) (ha_pos : ∀ i ∈ Finset.Icc 1 k, 0 < a i)
    (hex : ∀ zPt A, 0 ≤ A → ∃ u ∈ domG, IsMinOn (remProxObj g ψ x₀ zPt A) domG u)
    (J J' : ℕ → Ω → Fin m) (ω : Ω) {x : E} (hx : x ∈ domG) :
    remA a k * gmviGap F g (remAvgX domG Fcomp g ψ x₀ p a J J' k ω) x ≤
      (∑ i ∈ Finset.Icc 1 k, remErr domG F Fcomp pNorm g ψ 0 x₀ p a J J' (fun _ ↦ x) i ω) +
        bregmanDivergence ψ x x₀ -
        (1 / 2 : ℝ) * pNorm (x - remX domG Fcomp g ψ x₀ p a J J' k ω) ^ 2 := by
  have h1 := gmviGap_remAvgXDet_le (Fcomp := Fcomp) hp_neg hmono le_rfl
    (TauCeti.isStronglyConvexWrt_zero_iff.mpr hg_conv) hpsi_sc hx₀ hψ_diff0 p ha_nn
    (fun r ↦ J r ω) (fun r ↦ J' r ω) hex (remA_pos_of_Icc ha_nn hk ha_pos) hx
  rw [le_div_iff₀ (remA_pos_of_Icc ha_nn hk ha_pos)] at h1; simpa only [remAvgX_apply, remX_apply,
    remErr_apply, remErrDet_apply, remFhat_apply, mul_comm (remA a k), zero_mul, mul_zero,
    zero_add] using h1

omit mΩ in private lemma remAvgX_gap_fac {m : ℕ} [NeZero m] (domG : Set E) (F : E → E)
    (Fcomp : Fin m → E → E) (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (J J' : ℕ → Ω → Fin m) (k : ℕ) : ∃ f : HistType m k → E → ℝ, ∀ ω x,
      gmviGap F g (remAvgX domG Fcomp g ψ x₀ p a J J' k ω) x = f (histMid k J J' ω) x := by
  refine ⟨fun u x ↦ gmviGap F g ((remA a k)⁻¹ • ∑ i ∈ Finset.Icc 1 k,
    a i • padX domG Fcomp g ψ x₀ p a k u i) x, fun ω x ↦ ?_⟩
  rw [remAvgX_apply, remAvgXDet_apply]; congr 2; exact Finset.sum_congr rfl fun i hi ↦ by
    rw [← remX_apply, ((remDet_padMid k ω).1 (Finset.mem_Icc.mp hi).2).1]

/-- **Theorem 1 Case 2 (Non-Compact Random-`x`, General Dual Norm; `main.tex:538–541`)**: for any
random `x : Ω → domG` (without compactness of `domG` or global `DifferentiableAt` on `domG`) and
arbitrary dual norm pair `IsDualNormPair pNorm qNorm`, under `(75 / 2) * Lval^2 * a_i^2 ≤ 1 / 4`,
`hdiff_x₀`, and `hdiff_prox`, `E[gmviGap F g (remAvgX ... k ω) (x ω)] ≤
  2 * E[D_ψ(x ω, x₀)] / A_k`. -/
theorem integral_gmviGap_remAvgX_random_le [CompleteSpace E] {μ : Measure Ω}
    {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m] {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') {domG : Set E} {F : E → E} {Fcomp : Fin m → E → E}
    (hsum : IsFiniteSumDecomp domG F Fcomp) (hmono : GameTheory.IsMonotoneOperatorOn domG F)
    {pNorm qNorm g ψ : E → ℝ} {Lval : ℝ} (hd : TauCeti.IsDualNormPair pNorm qNorm)
    (hg_conv : ConvexOn ℝ domG g) (hpsi_sc : TauCeti.IsStronglyConvexWrt domG pNorm 1 ψ)
    {x₀ : E} (hx₀ : x₀ ∈ domG) (hdiff_x₀ : DifferentiableAt ℝ ψ x₀)
    (hdiff_prox : ∀ y ∈ domG, DifferentiableAt ℝ ψ y → ∀ v : E, ∀ w ∈ domG,
      IsMinOn (Optimization.bregmanProxObj ψ (innerSL ℝ v) 1 y) domG w → DifferentiableAt ℝ ψ w)
    (hex : ∀ zPt A, 0 ≤ A → ∃ u ∈ domG, IsMinOn (remProxObj g ψ x₀ zPt A) domG u)
    (hex_ghost : ∀ y ∈ domG, DifferentiableAt ℝ ψ y → ∀ v : E,
      ∃ u ∈ domG, IsMinOn (Optimization.bregmanProxObj ψ (innerSL ℝ v) 1 y) domG u)
    (hp_pos : ∀ j, 0 < p j) (hq_pos : ∀ j, 0 < q j)
    (hlpq : IsLpqBound domG pNorm qNorm Fcomp p q Lval) {a : ℕ → ℝ} (ha0 : a 0 = 0)
    (ha_nn : ∀ r, 0 ≤ a r) {k : ℕ} (hk : 1 ≤ k) (ha_pos : ∀ i ∈ Finset.Icc 1 k, 0 < a i)
    (hstep_growth : ∀ j : Fin m, ∀ i, 2 ≤ i → i ≤ k → a i ^ 2 ≤ (1 + q j / 5) * a (i - 1) ^ 2)
    (hstep_Lpq : ∀ i ∈ Finset.Icc 1 k, (75 / 2 : ℝ) * Lval ^ 2 * a i ^ 2 - 1 / 4 ≤ 0)
    (x : Ω → E) (hx_mem : ∀ ω, x ω ∈ domG) (hx_int : Integrable x μ)
    (hx_D : Integrable (fun ω ↦ bregmanDivergence ψ (x ω) x₀) μ)
    (hx_pSq : Integrable (fun ω ↦ pNorm (x ω - remX domG Fcomp g ψ x₀ p a J J' k ω) ^ 2) μ)
    (hgap_int : Integrable (fun ω ↦ gmviGap F g (remAvgX domG Fcomp g ψ x₀ p a J J' k ω) (x ω)) μ) :
    ∫ ω, gmviGap F g (remAvgX domG Fcomp g ψ x₀ p a J J' k ω) (x ω) ∂μ ≤
      2 * (∫ ω, bregmanDivergence ψ (x ω) x₀ ∂μ) / remA a k :=
  caseTwo_dual_random_of hs hsum hx₀ hdiff_x₀ hdiff_prox hex hex_ghost hp_pos hq_pos ha0 ha_nn hk
    ha_pos hstep_growth hd hpsi_sc hlpq x hx_mem hx_int hx_D hx_pSq _ hgap_int (fun ω ↦ by
      simpa only [remErr_apply] using remAvgX_pw_gap_le domG F Fcomp hd.neg_left hmono hg_conv
        hpsi_sc hx₀ hdiff_x₀ p ha_nn hk ha_pos hex J J' ω (hx_mem ω)) hstep_Lpq

section CompactSupCaseTwo

variable {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m] {p q : Fin m → ℝ}
  {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')
  {domG : Set E} {F : E → E} {Fcomp : Fin m → E → E} {pNorm qNorm g ψ : E → ℝ} {x₀ : E}
  [CompleteSpace E] {Lval : ℝ} (hsum : IsFiniteSumDecomp domG F Fcomp)
  (hcomp : IsCompact domG) (hg_lsc : LowerSemicontinuousOn g domG) (hψ_cont : ContinuousOn ψ domG)
  (hx₀ : x₀ ∈ domG) (hdiff_x₀ : DifferentiableAt ℝ ψ x₀)
  (hdiff_prox : ∀ y ∈ domG, DifferentiableAt ℝ ψ y → ∀ v : E, ∀ w ∈ domG,
    IsMinOn (Optimization.bregmanProxObj ψ (innerSL ℝ v) 1 y) domG w → DifferentiableAt ℝ ψ w)
  (hp_pos : ∀ j, 0 < p j) (hq_pos : ∀ j, 0 < q j) {a : ℕ → ℝ} (ha0 : a 0 = 0)
  (ha_nn : ∀ r, 0 ≤ a r) {k : ℕ} (hk : 1 ≤ k) (ha_pos : ∀ i ∈ Finset.Icc 1 k, 0 < a i)
  (hstep_growth : ∀ j : Fin m, ∀ i, 2 ≤ i → i ≤ k → a i ^ 2 ≤ (1 + q j / 5) * a (i - 1) ^ 2)

include hs hcomp hψ_cont hx₀ in omit [CompleteSpace E] in
private lemma compact_sup_setup (pNorm : E → ℝ) (G : Ω → E → ℝ) (fG : HistType m k → E → ℝ)
    (hG_fac : ∀ ω x, G ω x = fG (histMid k J J' ω) x)
    (hG_max : ∀ ω, ∃ xStar ∈ domG, IsMaxOn (G ω) domG xStar) :
    ∃ xMax : Ω → E, (∀ ω, xMax ω ∈ domG ∧ IsMaxOn (G ω) domG (xMax ω)) ∧
      (∀ ω, sSup ((G ω) '' domG) = G ω (xMax ω)) ∧
      Integrable (fun ω ↦ sSup ((G ω) '' domG)) μ ∧ Integrable xMax μ ∧
      Integrable (fun ω ↦ pNorm (xMax ω - remX domG Fcomp g ψ x₀ p a J J' k ω) ^ 2) μ ∧
      Integrable (fun ω ↦ bregmanDivergence ψ (xMax ω) x₀) μ ∧
      (∫ ω, bregmanDivergence ψ (xMax ω) x₀ ∂μ ≤
        sSup ((fun y ↦ bregmanDivergence ψ y x₀) '' domG)) := by
  classical
  have := hs.isProbabilityMeasure
  let xMaxOfHist : HistType m k → E := fun u ↦
    if h : ∃ y ∈ domG, IsMaxOn (fG u) domG y then Classical.choose h else x₀
  let xMax : Ω → E := fun ω ↦ xMaxOfHist (histMid k J J' ω)
  have hxMax_spec (ω : Ω) : xMax ω ∈ domG ∧ IsMaxOn (G ω) domG (xMax ω) := by
    have hex_u : ∃ y ∈ domG, IsMaxOn (fG (histMid k J J' ω)) domG y :=
      let ⟨y, hy, hm⟩ := hG_max ω; ⟨y, hy, fun z hz ↦ by simpa only [← hG_fac ω] using hm hz⟩
    have hc := Classical.choose_spec hex_u
    rw [show xMax ω = Classical.choose hex_u from dite_eq_left_of_eq_true (eq_true hex_u)]
    exact ⟨hc.1, fun z hz ↦ by simpa only [hG_fac ω] using hc.2 hz⟩
  have hsSup_eq (ω : Ω) : sSup ((G ω) '' domG) = G ω (xMax ω) := le_antisymm
    (csSup_le (Set.Nonempty.image _ ⟨x₀, hx₀⟩) fun _ ⟨_, hy, h⟩ ↦ h ▸ (hxMax_spec ω).2 hy)
    (le_csSup ⟨G ω (xMax ω), fun _ ⟨_, hy, h⟩ ↦ h ▸ (hxMax_spec ω).2 hy⟩
      ⟨xMax ω, (hxMax_spec ω).1, rfl⟩)
  have hint_D := int_of_histMid hs (fun ω ↦ bregmanDivergence ψ (xMax ω) x₀)
    (fun u : HistType m k ↦ bregmanDivergence ψ (xMaxOfHist u) x₀) fun _ ↦ rfl
  have hD_bdd : BddAbove ((fun y ↦ bregmanDivergence ψ y x₀) '' domG) := (((hψ_cont.sub
    continuousOn_const).sub (((fderiv ℝ ψ x₀).continuous.comp (continuous_id.sub
    continuous_const)).continuousOn)).congr fun y _ ↦ bregmanDivergence_def ψ y
    x₀).upperSemicontinuousOn.bddAbove_of_isCompact hcomp
  refine ⟨xMax, hxMax_spec, hsSup_eq,
    int_of_histMid hs (k := k) (fun ω ↦ sSup ((G ω) '' domG)) (fun u ↦ fG u (xMaxOfHist u))
      (fun ω ↦ by rw [hsSup_eq ω, hG_fac ω (xMax ω)]),
    int_of_histMid hs xMax xMaxOfHist (fun _ ↦ rfl),
    int_of_histMid hs (k := k) _ (fun u ↦ pNorm (xMaxOfHist u - padX domG Fcomp g ψ x₀ p a k u k) ^
      2) (fun ω ↦ by dsimp only [xMax]; rw [((remDet_padMid k ω).1 le_rfl).1]), hint_D, ?_⟩
  simpa only [integral_const, probReal_univ, one_smul] using integral_mono hint_D
    (integrable_const _) fun ω ↦ le_csSup hD_bdd ⟨xMax ω, (hxMax_spec ω).1, rfl⟩

omit [CompleteSpace E] in private lemma caseTwo_compact_aux (hcomp : IsCompact domG)
    (hg_lsc : LowerSemicontinuousOn g domG) (hψ_cont : ContinuousOn ψ domG) (hx₀ : x₀ ∈ domG) :
    (∀ zPt A, 0 ≤ A → ∃ u ∈ domG, IsMinOn (remProxObj g ψ x₀ zPt A) domG u) ∧
      (∀ y ∈ domG, DifferentiableAt ℝ ψ y → ∀ v : E,
        ∃ u ∈ domG, IsMinOn (Optimization.bregmanProxObj ψ (innerSL ℝ v) 1 y) domG u) :=
  ⟨fun _ _ hA ↦ exists_isMinOn_remProxObj_of_isCompact ⟨x₀, hx₀⟩ hcomp hg_lsc hψ_cont hA,
   fun y _ _ v ↦ hcomp.exists_isMinOn ⟨x₀, hx₀⟩
     (Optimization.continuousOn_bregmanProxObj (innerSL ℝ v) 1 y hψ_cont)⟩

include hs hsum hcomp hg_lsc hψ_cont hx₀ hdiff_x₀ hdiff_prox hp_pos hq_pos ha0 ha_nn hk ha_pos
  hstep_growth

lemma caseTwo_compact_dual_of (hd : TauCeti.IsDualNormPair pNorm qNorm)
    (hpsi_sc : TauCeti.IsStronglyConvexWrt domG pNorm 1 ψ)
    (hlpq : IsLpqBound domG pNorm qNorm Fcomp p q Lval) (G : Ω → E → ℝ)
    (fG : HistType m k → E → ℝ) (hG_fac : ∀ ω x, G ω x = fG (histMid k J J' ω) x)
    (hG_max : ∀ ω, ∃ xStar ∈ domG, IsMaxOn (G ω) domG xStar)
    (hG_pw : (∀ zPt A, 0 ≤ A → ∃ u ∈ domG, IsMinOn (remProxObj g ψ x₀ zPt A) domG u) →
      ∀ ω, ∀ x ∈ domG, remA a k * G ω x ≤ (∑ i ∈ Finset.Icc 1 k, remErr domG F Fcomp pNorm g ψ 0
        x₀ p a J J' (fun _ ↦ x) i ω) + bregmanDivergence ψ x x₀ -
        (1 / 2 : ℝ) * pNorm (x - remX domG Fcomp g ψ x₀ p a J J' k ω) ^ 2)
    (hstep_Lpq : ∀ i ∈ Finset.Icc 1 k, (75 / 2 : ℝ) * Lval ^ 2 * a i ^ 2 - 1 / 4 ≤ 0) :
    ∫ ω, sSup ((G ω) '' domG) ∂μ ≤
      2 * sSup ((fun y ↦ bregmanDivergence ψ y x₀) '' domG) / remA a k := by
  obtain ⟨hex, hex_ghost⟩ := caseTwo_compact_aux hcomp hg_lsc hψ_cont hx₀
  obtain ⟨xMax, hxMax, hsSup_eq, hsup_int, hx_int, hx_pSq, hx_D, hD_le⟩ :=
    compact_sup_setup hs hcomp hψ_cont hx₀ pNorm G fG hG_fac hG_max
  exact (caseTwo_dual_random_of hs hsum hx₀ hdiff_x₀ hdiff_prox hex hex_ghost hp_pos hq_pos ha0
    ha_nn hk ha_pos hstep_growth hd hpsi_sc hlpq xMax (fun ω ↦ (hxMax ω).1) hx_int hx_D hx_pSq _
    hsup_int (fun ω ↦ by rw [hsSup_eq ω]; simpa only [remErr_apply] using hG_pw hex ω _ (hxMax
      ω).1) hstep_Lpq).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD_le (by
      norm_num)) (remA_pos_of_Icc ha_nn hk ha_pos).le)

end CompactSupCaseTwo

/-- **Theorem 1 Case 2 (General Dual Norm, `γ = 0`; `main.tex:428–432, 462–477, 525–544`)**:
for arbitrary `IsDualNormPair pNorm qNorm`, under `(75 / 2) * Lval^2 * a_i^2 - 1 / 4 ≤ 0`,
`hdiff_x₀`, and `hdiff_prox`,
`E[sup_{x ∈ domG} gmviGap F g (remAvgX ... k ω) x] ≤ 2 * sup_{y ∈ domG} D_ψ(y, x₀) / A_k`. -/
theorem integral_supGmviGap_remAvgX_le [CompleteSpace E] {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ}
    {m : ℕ} [NeZero m] {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') {domG : Set E} {F : E → E} {Fcomp : Fin m → E → E}
    (hsum : IsFiniteSumDecomp domG F Fcomp) (hmono : GameTheory.IsMonotoneOperatorOn domG F)
    {pNorm qNorm g ψ : E → ℝ} {Lval : ℝ} (hd : TauCeti.IsDualNormPair pNorm qNorm)
    (hcomp : IsCompact domG) (hF_cont : ContinuousOn F domG) (hg_conv : ConvexOn ℝ domG g)
    (hg_lsc : LowerSemicontinuousOn g domG) (hpsi_sc : TauCeti.IsStronglyConvexWrt domG pNorm 1 ψ)
    (hψ_cont : ContinuousOn ψ domG) {x₀ : E} (hx₀ : x₀ ∈ domG) (hdiff_x₀ : DifferentiableAt ℝ ψ x₀)
    (hdiff_prox : ∀ y ∈ domG, DifferentiableAt ℝ ψ y → ∀ v : E, ∀ w ∈ domG,
      IsMinOn (Optimization.bregmanProxObj ψ (innerSL ℝ v) 1 y) domG w → DifferentiableAt ℝ ψ w)
    (hp_pos : ∀ j, 0 < p j) (hq_pos : ∀ j, 0 < q j)
    (hlpq : IsLpqBound domG pNorm qNorm Fcomp p q Lval) {a : ℕ → ℝ} (ha0 : a 0 = 0)
    (ha_nn : ∀ r, 0 ≤ a r) {k : ℕ} (hk : 1 ≤ k) (ha_pos : ∀ i ∈ Finset.Icc 1 k, 0 < a i)
    (hstep_growth : ∀ j : Fin m, ∀ i, 2 ≤ i → i ≤ k → a i ^ 2 ≤ (1 + q j / 5) * a (i - 1) ^ 2)
    (hstep_Lpq : ∀ i ∈ Finset.Icc 1 k, (75 / 2 : ℝ) * Lval ^ 2 * a i ^ 2 - 1 / 4 ≤ 0) :
    ∫ ω, supGmviGap domG F g (remAvgX domG Fcomp g ψ x₀ p a J J' k ω) ∂μ ≤
      2 * sSup ((fun y ↦ bregmanDivergence ψ y x₀) '' domG) / remA a k := by
  obtain ⟨f, hf⟩ := remAvgX_gap_fac domG F Fcomp g ψ x₀ p a J J' k
  simpa only [supGmviGap_apply] using caseTwo_compact_dual_of hs hsum hcomp hg_lsc hψ_cont hx₀
    hdiff_x₀ hdiff_prox hp_pos hq_pos ha0 ha_nn hk ha_pos hstep_growth hd hpsi_sc hlpq _ f hf
    (fun _ ↦ exists_isMaxOn_gmviGap ⟨x₀, hx₀⟩ hcomp hF_cont hg_lsc _) (fun hex ω _ hx ↦
      remAvgX_pw_gap_le domG F Fcomp hd.neg_left hmono hg_conv hpsi_sc hx₀ hdiff_x₀ p ha_nn hk
        ha_pos hex J J' ω hx) hstep_Lpq

end ThreeFifthsErrorBoundAndCaseTwo

end Papers.arxiv_2411_00979
