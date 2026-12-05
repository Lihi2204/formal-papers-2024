module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ya-xiang Yuan, Yi Zhang, "A Symplectic
   Discretization Based Proximal Point Algorithm for Convex Minimization", arXiv:2412.09077,
   https://arxiv.org/abs/2412.09077. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_09077.Algorithms

import Papers.arxiv_2412_09077.Auxiliary

/-!
# Convergence Rates for Preconditioned PPA and Güler's Accelerated PPA

This module formalizes the foundational discrete-time convergence rate analyses from Section 1.1
of Yuan–Zhang (`arXiv:2412.09077v1`) on an arbitrary real Hilbert space `H`:

1. $O(1 / \sum_{i < k} \rho_i)$ last-iterate convergence rate of preconditioned and standard PPA
   (`Papers.arxiv_2412_09077.ppaSeq_rate_bound`,
   `Papers.arxiv_2412_09077.ppaSeq_id_rate_bound`).
2. $O(1 / (A (\sum_{i < k} \sqrt{\rho_i})^2))$ convergence rate of Güler's accelerated PPA
   (`Papers.arxiv_2412_09077.gulerX_rate_bound`).

## Main declarations

* `Papers.arxiv_2412_09077.ppaSeq_rate_bound`: $O(1 / \sum_{i < k} \rho_i)$ convergence rate of
  `L`-preconditioned PPA.
* `Papers.arxiv_2412_09077.ppaSeq_id_rate_bound`: specialization to standard Euclidean PPA
  (`L = ContinuousLinearMap.id ℝ H`).
* `Papers.arxiv_2412_09077.gulerX_rate_bound`: $O(1 / (A (\sum_{i < k} \sqrt{\rho_i})^2))$
  convergence rate of Güler's accelerated PPA.

## Source correspondence

* Section 1.1 of `arXiv:2412.09077v1` (`Manuscript.tex`, lines 98–108, `\eqref{eq:ppa}`):
  `Papers.arxiv_2412_09077.ppaSeq_rate_bound`,
  `Papers.arxiv_2412_09077.ppaSeq_id_rate_bound`.
* Section 1.1 of `arXiv:2412.09077v1` (`Manuscript.tex`, lines 112–131,
  `\eqref{eq:apparate}`): `Papers.arxiv_2412_09077.gulerX_rate_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2412_09077

section ExistingPPANoComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma gulerAlpha_mem_Ioo {u : ℝ} (hu : 0 < u) :
    (Real.sqrt (u ^ 2 + 4 * u) - u) / 2 ∈ Set.Ioo 0 1 := by
  have h1 : u < Real.sqrt (u ^ 2 + 4 * u) :=
    (Real.sqrt_sq hu.le).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith))
  have h2 : Real.sqrt (u ^ 2 + 4 * u) < u + 2 :=
    (Real.sqrt_lt_sqrt (by positivity) (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))
  exact ⟨by linarith, by linarith⟩

private lemma gulerA_pos (f : H → EReal) {ρ : ℕ → ℝ} (hρ : ∀ i, 0 < ρ i)
    (x₀ : H) {A : ℝ} (hA : 0 < A) (k : ℕ) : 0 < gulerA f ρ x₀ A k := by
  induction k with
  | zero => simpa [gulerA_zero] using hA
  | succ k ih =>
    rw [gulerA_succ, gulerAlpha_def]
    have hmem := gulerAlpha_mem_Ioo (mul_pos ih (hρ k))
    rw [mul_assoc]
    exact mul_pos (sub_pos.2 hmem.2) ih

private lemma gulerAlpha_at_mem_Ioo (f : H → EReal) {ρ : ℕ → ℝ} (hρ : ∀ i, 0 < ρ i)
    (x₀ : H) {A : ℝ} (hA : 0 < A) (k : ℕ) :
    gulerAlpha (gulerA f ρ x₀ A k) (ρ k) ∈ Set.Ioo 0 1 := by
  rw [gulerAlpha_def, mul_assoc]
  exact gulerAlpha_mem_Ioo (mul_pos (gulerA_pos f hρ x₀ hA k) (hρ k))

private lemma gulerA_inv_sqrt_step (f : H → EReal) {ρ : ℕ → ℝ} (hρ : ∀ i, 0 < ρ i)
    (x₀ : H) {A : ℝ} (hA : 0 < A) (k : ℕ) :
    (1 / 2 : ℝ) * Real.sqrt (ρ k) ≤
      Real.sqrt ((gulerA f ρ x₀ A (k + 1))⁻¹) - Real.sqrt ((gulerA f ρ x₀ A k)⁻¹) := by
  set A_k := gulerA f ρ x₀ A k
  set A_next := gulerA f ρ x₀ A (k + 1)
  set α := gulerAlpha A_k (ρ k)
  have hAk_pos : 0 < A_k := gulerA_pos f hρ x₀ hA k
  have hAnext_pos : 0 < A_next := gulerA_pos f hρ x₀ hA (k + 1)
  have hα_mem : α ∈ Set.Ioo 0 1 := gulerAlpha_at_mem_Ioo f hρ x₀ hA k
  have hAnext_eq : A_next = (1 - α) * A_k := gulerA_succ f ρ x₀ A k
  have hα_sq : α ^ 2 = A_next * ρ k := by
    rw [hAnext_eq]; simpa [mul_assoc] using gulerAlpha_sq (mul_nonneg hAk_pos.le (hρ k).le)
  have hBk_eq : A_k⁻¹ = (1 - α) * A_next⁻¹ := by
    rw [hAnext_eq]; field_simp [hAk_pos.ne', (sub_pos.2 hα_mem.2).ne']
  have hsqrt_Bk : Real.sqrt (A_k⁻¹) = Real.sqrt (1 - α) * Real.sqrt (A_next⁻¹) := by
    rw [hBk_eq, Real.sqrt_mul (sub_pos.2 hα_mem.2).le]
  have hsqrt_ρ : Real.sqrt (ρ k) = α * Real.sqrt (A_next⁻¹) := by
    have hρ_eq : ρ k = α ^ 2 * A_next⁻¹ := by rw [hα_sq]; field_simp [hAnext_pos.ne']
    rw [hρ_eq, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα_mem.1.le]
  have hden_le : 1 + Real.sqrt (1 - α) ≤ 2 := by
    linarith [Real.sqrt_le_one.2 (by linarith [hα_mem.1] : 1 - α ≤ 1)]
  have hdiff_id : (1 - Real.sqrt (1 - α)) * (1 + Real.sqrt (1 - α)) = α := by
    nlinarith [Real.sq_sqrt (sub_pos.2 hα_mem.2).le]
  have hfrac : α / 2 ≤ 1 - Real.sqrt (1 - α) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    nlinarith [hdiff_id, hden_le,
      sub_nonneg.2 (Real.sqrt_le_one.2 (by linarith [hα_mem.1] : 1 - α ≤ 1))]
  rw [hsqrt_Bk, hsqrt_ρ]; nlinarith [Real.sqrt_nonneg (A_next⁻¹)]

end ExistingPPANoComplete

section ExistingPPA

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma ppaSeq_apply_succ_ne_top {L : H →L[ℝ] H} {f : H → EReal}
    (hL : IsPosDefOp L) (hf : IsClosedProperConvex f) {ρ : ℕ → ℝ} (hρ : ∀ i, 0 < ρ i)
    (x₀ : H) (i : ℕ) : f (ppaSeq L f ρ x₀ (i + 1)) ≠ ⊤ := by
  rw [ppaSeq_succ]
  exact apply_precondProx_ne_top hL hf (hρ i) _

private lemma ppaSeq_apply_succ_le {L : H →L[ℝ] H} {f : H → EReal}
    (hL : IsPosDefOp L) (hf : IsClosedProperConvex f) {ρ : ℕ → ℝ} (hρ : ∀ i, 0 < ρ i)
    (x₀ : H) {i : ℕ} (hi : 1 ≤ i) :
    (f (ppaSeq L f ρ x₀ (i + 1))).toReal ≤ (f (ppaSeq L f ρ x₀ i)).toReal := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  set x := ppaSeq L f ρ x₀ (m + 1)
  set xNext := ppaSeq L f ρ x₀ (m + 2)
  have hx_top : f x ≠ ⊤ := ppaSeq_apply_succ_ne_top hL hf hρ x₀ m
  have hmem : xNext ∈ precondProxSet L f (ρ (m + 1)) x := by
    rw [show xNext = precondProx L f (ρ (m + 1)) x from ppaSeq_succ L f ρ x₀ (m + 1)]
    exact precondProx_mem_precondProxSet hL hf (hρ (m + 1)) x
  have hmin := (mem_precondProxSet_iff.1 hmem) x
  rw [precondProxObj_def, precondProxObj_def, sub_self, normL_zero, zero_pow two_ne_zero,
    mul_zero, EReal.coe_zero, add_zero] at hmin
  have hle : f xNext ≤ f x :=
    (le_add_of_nonneg_right (EReal.coe_nonneg.2
      (mul_nonneg (inv_nonneg.2 (by linarith [hρ (m + 1)])) (sq_nonneg _)))).trans hmin
  exact EReal.toReal_le_toReal hle (apply_ne_bot hf xNext) hx_top

private lemma ppaSeq_antitone_toReal {L : H →L[ℝ] H} {f : H → EReal}
    (hL : IsPosDefOp L) (hf : IsClosedProperConvex f) {ρ : ℕ → ℝ} (hρ : ∀ i, 0 < ρ i)
    (x₀ : H) {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) :
    (f (ppaSeq L f ρ x₀ k)).toReal ≤ (f (ppaSeq L f ρ x₀ i)).toReal := by
  induction hik with
  | refl => exact le_rfl
  | step hle ih => exact (ppaSeq_apply_succ_le hL hf hρ x₀ (hi.trans hle)).trans ih

private lemma ppaSeq_step_lyapunov {L : H →L[ℝ] H} {f : H → EReal}
    (hL : IsPosDefOp L) (hf : IsClosedProperConvex f) {ρ : ℕ → ℝ} (hρ : ∀ i, 0 < ρ i)
    (x₀ : H) {xStar : H} (hxStar : xStar ∈ minimizerSet f) (i : ℕ) :
    ρ i * ((f (ppaSeq L f ρ x₀ (i + 1))).toReal - minValue f) ≤
      (1 / 2 : ℝ) * normL L (ppaSeq L f ρ x₀ i - xStar) ^ 2 -
        (1 / 2 : ℝ) * normL L (ppaSeq L f ρ x₀ (i + 1) - xStar) ^ 2 := by
  set x := ppaSeq L f ρ x₀ i
  set xNext := ppaSeq L f ρ x₀ (i + 1)
  have hρi : 0 < ρ i := hρ i
  have hsubg : (ρ i)⁻¹ • L (x - xNext) ∈ TauCeti.subdifferential (innerₗ H) f xNext := by
    rw [show xNext = precondProx L f (ρ i) x from ppaSeq_succ L f ρ x₀ i]
    exact subgrad_precondProx_mem_subdifferential hL hf hρi x
  have hval := toReal_sub_toReal_le_inner_of_mem_subdifferential hsubg
    (minimizer_apply_ne_top hf.isProper hxStar)
  rw [minimizer_toReal_eq_minValue hxStar, real_inner_smul_left, ← innerL_def] at hval
  have hmul := mul_le_mul_of_nonneg_left hval hρi.le
  rw [← mul_assoc, mul_inv_cancel₀ hρi.ne', one_mul] at hmul
  have hid := half_normL_sub_sq_sub_eq_add hL.isPositive x xNext xStar
  have hpos_sq : 0 ≤ (1 / 2 : ℝ) * normL L (x - xNext) ^ 2 := by positivity
  linarith [hid, hmul, hpos_sq]

/-- **Preconditioned Proximal Point Algorithm convergence rate.** For a positive definite
operator `L`, closed proper convex `f` with nonempty minimizer set, positive step sizes `ρ`, and
`k ≥ 1`,
`(f (x_k)).toReal - minValue f ≤ distL L x₀ (minimizerSet f) ^ 2 / (2 * ∑ i < k, ρ_i)`.
-/
theorem ppaSeq_rate_bound {L : H →L[ℝ] H} {f : H → EReal}
    (hL : IsPosDefOp L) (hf : IsClosedProperConvex f) (hΩ : (minimizerSet f).Nonempty)
    {ρ : ℕ → ℝ} (hρ : ∀ i, 0 < ρ i) (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    (f (ppaSeq L f ρ x₀ k)).toReal - minValue f ≤
      distL L x₀ (minimizerSet f) ^ 2 / (2 * ∑ i ∈ Finset.range k, ρ i) := by
  have hsum_pos : 0 < ∑ i ∈ Finset.range k, ρ i :=
    Finset.sum_pos (fun i _ ↦ hρ i) ⟨0, Finset.mem_range.2 hk⟩
  have hfor : ∀ xStar ∈ minimizerSet f,
      (f (ppaSeq L f ρ x₀ k)).toReal - minValue f ≤
        0 + (2 * ∑ i ∈ Finset.range k, ρ i)⁻¹ * normL L (x₀ - xStar) ^ 2 :=
    fun xStar hxStar ↦ by
      have hterm : ∀ i ∈ Finset.range k,
          ρ i * ((f (ppaSeq L f ρ x₀ k)).toReal - minValue f) ≤
            (1 / 2 : ℝ) * normL L (ppaSeq L f ρ x₀ i - xStar) ^ 2 -
              (1 / 2 : ℝ) * normL L (ppaSeq L f ρ x₀ (i + 1) - xStar) ^ 2 := fun i hi ↦ by
        have hik : i + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.1 hi)
        have hmono := ppaSeq_antitone_toReal hL hf hρ x₀ (Nat.succ_le_succ (Nat.zero_le i)) hik
        have hmul : ρ i * ((f (ppaSeq L f ρ x₀ k)).toReal - minValue f) ≤
            ρ i * ((f (ppaSeq L f ρ x₀ (i + 1))).toReal - minValue f) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right hmono _) (hρ i).le
        exact hmul.trans (ppaSeq_step_lyapunov hL hf hρ x₀ hxStar i)
      have hsum := Finset.sum_le_sum hterm
      rw [← Finset.sum_mul, Finset.sum_range_sub'
        (fun n ↦ (1 / 2 : ℝ) * normL L (ppaSeq L f ρ x₀ n - xStar) ^ 2) k, ppaSeq_zero] at hsum
      have hnonneg : 0 ≤ (1 / 2 : ℝ) * normL L (ppaSeq L f ρ x₀ k - xStar) ^ 2 := by positivity
      have hle : (∑ i ∈ Finset.range k, ρ i) * ((f (ppaSeq L f ρ x₀ k)).toReal - minValue f) ≤
          (1 / 2 : ℝ) * normL L (x₀ - xStar) ^ 2 := by linarith
      rw [zero_add, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      linarith
  have hinf := le_add_mul_distL_sq_of_forall hΩ (by positivity) hfor
  rw [zero_add, inv_mul_eq_div, mul_comm] at hinf
  exact hinf.trans_eq (by ring)

/-- **Standard Proximal Point Algorithm convergence rate** (specialization of
`Papers.arxiv_2412_09077.ppaSeq_rate_bound` to `L = ContinuousLinearMap.id ℝ H`). -/
theorem ppaSeq_id_rate_bound {f : H → EReal}
    (hf : IsClosedProperConvex f) (hΩ : (minimizerSet f).Nonempty)
    {ρ : ℕ → ℝ} (hρ : ∀ i, 0 < ρ i) (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    (f (ppaSeq (ContinuousLinearMap.id ℝ H) f ρ x₀ k)).toReal - minValue f ≤
      distL (ContinuousLinearMap.id ℝ H) x₀ (minimizerSet f) ^ 2 /
        (2 * ∑ i ∈ Finset.range k, ρ i) :=
  ppaSeq_rate_bound isPosDefOp_id hf hΩ hρ x₀ hk

private lemma gulerX_ne_top {f : H → EReal} (hf : IsClosedProperConvex f)
    {ρ : ℕ → ℝ} (hρ : ∀ i, 0 < ρ i) {x₀ : H} (hx₀ : f x₀ ≠ ⊤) (A : ℝ) (k : ℕ) :
    f (gulerX f ρ x₀ A k) ≠ ⊤ := by
  cases k with
  | zero => simpa [gulerX_zero] using hx₀
  | succ k => rw [gulerX_succ]; exact apply_precondProx_ne_top isPosDefOp_id hf (hρ k) _

private lemma guler_lyapunov_step {f : H → EReal} (hf : IsClosedProperConvex f)
    {ρ : ℕ → ℝ} (hρ : ∀ i, 0 < ρ i) {x₀ : H} (hx₀ : f x₀ ≠ ⊤) {A : ℝ} (hA : 0 < A)
    {xStar : H} (hxStar : xStar ∈ minimizerSet f) (k : ℕ) :
    (gulerA f ρ x₀ A (k + 1))⁻¹ * ((f (gulerX f ρ x₀ A (k + 1))).toReal - minValue f) +
        (1 / 2 : ℝ) * ‖gulerV f ρ x₀ A (k + 1) - xStar‖ ^ 2 ≤
      (gulerA f ρ x₀ A k)⁻¹ * ((f (gulerX f ρ x₀ A k)).toReal - minValue f) +
        (1 / 2 : ℝ) * ‖gulerV f ρ x₀ A k - xStar‖ ^ 2 := by
  set A_k := gulerA f ρ x₀ A k; set A_next := gulerA f ρ x₀ A (k + 1)
  set α := gulerAlpha A_k (ρ k); set x_k := gulerX f ρ x₀ A k
  set x_next := gulerX f ρ x₀ A (k + 1); set y_k := gulerY f ρ x₀ A k
  set v_k := gulerV f ρ x₀ A k; set v_next := gulerV f ρ x₀ A (k + 1)
  have hAk_pos : 0 < A_k := gulerA_pos f hρ x₀ hA k
  have hAnext_pos : 0 < A_next := gulerA_pos f hρ x₀ hA (k + 1)
  have hα_mem : α ∈ Set.Ioo 0 1 := gulerAlpha_at_mem_Ioo f hρ x₀ hA k; have hρk : 0 < ρ k := hρ k
  have hAnext_eq : A_next = (1 - α) * A_k := gulerA_succ f ρ x₀ A k
  have hα_sq : α ^ 2 = A_next * ρ k := by
    rw [hAnext_eq]; simpa [mul_assoc] using gulerAlpha_sq (mul_nonneg hAk_pos.le hρk.le)
  set B_k := A_k⁻¹; set B_next := A_next⁻¹
  have hBnext_pos : 0 < B_next := inv_pos.2 hAnext_pos
  have hBk_eq : (1 - α) * B_next = B_k := by
    dsimp only [B_next, B_k]; rw [hAnext_eq]; field_simp [hAk_pos.ne', (sub_pos.2 hα_mem.2).ne']
  have hBnext_α_sq : B_next * α ^ 2 = ρ k := by
    dsimp only [B_next]; rw [hα_sq]; field_simp [hAnext_pos.ne']
  have hBnext_α : ρ k / α = B_next * α := by rw [← hBnext_α_sq]; field_simp [hα_mem.1.ne']
  set g := (ρ k)⁻¹ • (y_k - x_next)
  have hg_mem : g ∈ TauCeti.subdifferential (innerₗ H) f x_next := by
    simpa only [g, x_next, gulerX_succ, ContinuousLinearMap.id_apply] using
      subgrad_precondProx_mem_subdifferential isPosDefOp_id hf hρk y_k
  have hv_step : v_next - v_k = -(B_next * α) • g := by
    have hv_eq : v_next = v_k + α⁻¹ • (x_next - y_k) := gulerV_succ f ρ x₀ A k
    rw [hv_eq, add_sub_cancel_left,
      show x_next - y_k = -(ρ k • g) by
        simp only [g, smul_smul, mul_inv_cancel₀ hρk.ne', one_smul, neg_sub],
      smul_neg, neg_smul, smul_smul, ← div_eq_inv_mul, hBnext_α]
  have hnorm_diff : (1 / 2 : ℝ) * ‖v_next - xStar‖ ^ 2 - (1 / 2 : ℝ) * ‖v_k - xStar‖ ^ 2 =
      ⟪v_next - v_k, v_k - xStar⟫_ℝ + (1 / 2 : ℝ) * ‖v_next - v_k‖ ^ 2 := by
    rw [show v_next - xStar = (v_next - v_k) + (v_k - xStar) by abel, norm_add_sq_real]; ring
  have hnorm_sq : (1 / 2 : ℝ) * ‖v_next - v_k‖ ^ 2 = (1 / 2 : ℝ) * B_next * ρ k * ‖g‖ ^ 2 := by
    rw [hv_step, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (mul_nonneg hBnext_pos.le hα_mem.1.le), mul_pow, mul_pow,
      show B_next ^ 2 * α ^ 2 = B_next * (B_next * α ^ 2) by ring, hBnext_α_sq]; ring
  have hy_sub : α • (v_k - xStar) = (y_k - xStar) - (1 - α) • (x_k - xStar) := by
    have hy_eq : y_k = (1 - α) • x_k + α • v_k := gulerY_def f ρ x₀ A k; rw [hy_eq]; module
  have hinner_split : ⟪v_next - v_k, v_k - xStar⟫_ℝ =
      -B_next * ρ k * ‖g‖ ^ 2 - B_next * α * ⟪g, x_next - xStar⟫_ℝ -
        B_next * (1 - α) * ⟪g, x_next - x_k⟫_ℝ := by
    rw [hv_step, real_inner_smul_left,
      show -(B_next * α) * ⟪g, v_k - xStar⟫_ℝ = -B_next * ⟪g, α • (v_k - xStar)⟫_ℝ by
        rw [real_inner_smul_right]; ring,
      hy_sub, inner_sub_right, real_inner_smul_right,
      show y_k - xStar = ρ k • g + (x_next - xStar) by
        simp only [g, smul_smul, mul_inv_cancel₀ hρk.ne', one_smul]; abel,
      show x_k - xStar = -(x_next - x_k) + (x_next - xStar) by abel,
      inner_add_right, inner_add_right, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  have hsub_xStar := toReal_sub_toReal_le_inner_of_mem_subdifferential hg_mem
    (minimizer_apply_ne_top hf.isProper hxStar)
  rw [minimizer_toReal_eq_minValue hxStar] at hsub_xStar
  have hsub_xk := toReal_sub_toReal_le_inner_of_mem_subdifferential hg_mem
    (gulerX_ne_top hf hρ hx₀ A k)
  change (f x_next).toReal - (f x_k).toReal ≤ ⟪g, x_next - x_k⟫_ℝ at hsub_xk
  have h1 := mul_le_mul_of_nonneg_left hsub_xStar (mul_nonneg hBnext_pos.le hα_mem.1.le)
  have h2 := mul_le_mul_of_nonneg_left hsub_xk (mul_nonneg hBnext_pos.le (sub_pos.2 hα_mem.2).le)
  have hval_comb : B_next * ((f x_next).toReal - minValue f) - B_k * ((f x_k).toReal - minValue f) =
      B_next * α * ((f x_next).toReal - minValue f) +
        B_next * (1 - α) * ((f x_next).toReal - (f x_k).toReal) := by rw [← hBk_eq]; ring
  linarith [hnorm_diff, hnorm_sq, hinner_split, h1, h2, hval_comb,
    (by positivity : 0 ≤ (1 / 2 : ℝ) * B_next * ρ k * ‖g‖ ^ 2)]

/-- **Güler's Accelerated Proximal Point Algorithm convergence rate.** For closed proper convex
`f` with nonempty minimizer set, finite initial point `f x₀ ≠ ⊤`, `A > 0`, positive step sizes
`ρ`, and `k ≥ 1`,
`(f (gulerX f ρ x₀ A k)).toReal - minValue f ≤
  (4 / (A * (∑ i < k, √(ρ i)) ^ 2)) *
    ((f x₀).toReal - minValue f + (A / 2) * distL id x₀ (minimizerSet f) ^ 2)`.
-/
theorem gulerX_rate_bound {f : H → EReal} (hf : IsClosedProperConvex f)
    (hΩ : (minimizerSet f).Nonempty) {x₀ : H} (hx₀ : f x₀ ≠ ⊤) {A : ℝ} (hA : 0 < A)
    {ρ : ℕ → ℝ} (hρ : ∀ i, 0 < ρ i) {k : ℕ} (hk : 1 ≤ k) :
    (f (gulerX f ρ x₀ A k)).toReal - minValue f ≤
      (4 / (A * (∑ i ∈ Finset.range k, Real.sqrt (ρ i)) ^ 2)) *
        ((f x₀).toReal - minValue f +
          (A / 2) * distL (ContinuousLinearMap.id ℝ H) x₀ (minimizerSet f) ^ 2) := by
  have hS_pos : 0 < ∑ i ∈ Finset.range k, Real.sqrt (ρ i) :=
    Finset.sum_pos (fun i _ ↦ Real.sqrt_pos.2 (hρ i)) ⟨0, Finset.mem_range.2 hk⟩
  have hsqrt_B : (1 / 2 : ℝ) * ∑ i ∈ Finset.range k, Real.sqrt (ρ i) ≤
      Real.sqrt ((gulerA f ρ x₀ A k)⁻¹) := by
    have htele : (1 / 2 : ℝ) * ∑ i ∈ Finset.range k, Real.sqrt (ρ i) ≤
        Real.sqrt ((gulerA f ρ x₀ A k)⁻¹) - Real.sqrt ((gulerA f ρ x₀ A 0)⁻¹) := by
      rw [Finset.mul_sum, ← Finset.sum_range_sub (fun n ↦ Real.sqrt ((gulerA f ρ x₀ A n)⁻¹)) k]
      exact Finset.sum_le_sum fun i _ ↦ gulerA_inv_sqrt_step f hρ x₀ hA i
    linarith [Real.sqrt_nonneg ((gulerA f ρ x₀ A 0)⁻¹)]
  have hB_lower : (1 / 4 : ℝ) * (∑ i ∈ Finset.range k, Real.sqrt (ρ i)) ^ 2 ≤
      (gulerA f ρ x₀ A k)⁻¹ := by
    have hsq := pow_le_pow_left₀ (by positivity) hsqrt_B 2
    rw [Real.sq_sqrt (inv_nonneg.2 (gulerA_pos f hρ x₀ hA k).le)] at hsq; linarith
  have hAk_le : gulerA f ρ x₀ A k ≤ 4 / (∑ i ∈ Finset.range k, Real.sqrt (ρ i)) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hS_pos)]
    have hmul := mul_le_mul_of_nonneg_left hB_lower (gulerA_pos f hρ x₀ hA k).le
    rw [mul_inv_cancel₀ (gulerA_pos f hρ x₀ hA k).ne'] at hmul; linarith
  have hfor : ∀ xStar ∈ minimizerSet f,
      (f (gulerX f ρ x₀ A k)).toReal - minValue f ≤
        (4 / (A * (∑ i ∈ Finset.range k, Real.sqrt (ρ i)) ^ 2)) *
          ((f x₀).toReal - minValue f) +
          (2 / (∑ i ∈ Finset.range k, Real.sqrt (ρ i)) ^ 2) *
            normL (ContinuousLinearMap.id ℝ H) (x₀ - xStar) ^ 2 := fun xStar hxStar ↦ by
    have hΦ : (gulerA f ρ x₀ A k)⁻¹ * ((f (gulerX f ρ x₀ A k)).toReal - minValue f) +
          (1 / 2 : ℝ) * ‖gulerV f ρ x₀ A k - xStar‖ ^ 2 ≤
        (gulerA f ρ x₀ A 0)⁻¹ * ((f (gulerX f ρ x₀ A 0)).toReal - minValue f) +
          (1 / 2 : ℝ) * ‖gulerV f ρ x₀ A 0 - xStar‖ ^ 2 := by
      clear hk hS_pos hsqrt_B hB_lower hAk_le
      induction k with
      | zero => exact le_rfl
      | succ n ih => exact (guler_lyapunov_step hf hρ hx₀ hA hxStar n).trans ih
    rw [gulerA_zero, gulerX_zero, gulerV_zero] at hΦ
    have hB_val : (gulerA f ρ x₀ A k)⁻¹ * ((f (gulerX f ρ x₀ A k)).toReal - minValue f) ≤
        A⁻¹ * ((f x₀).toReal - minValue f) + (1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2 := by
      linarith [(by positivity : 0 ≤ (1 / 2 : ℝ) * ‖gulerV f ρ x₀ A k - xStar‖ ^ 2)]
    have hmul := mul_le_mul_of_nonneg_left hB_val (gulerA_pos f hρ x₀ hA k).le
    rw [← mul_assoc, mul_inv_cancel₀ (gulerA_pos f hρ x₀ hA k).ne', one_mul] at hmul
    have hx₀_gap : 0 ≤ A⁻¹ * ((f x₀).toReal - minValue f) + (1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2 :=
      add_nonneg (mul_nonneg (inv_nonneg.2 hA.le) (sub_minValue_nonneg hf.isProper hΩ hx₀))
        (by positivity)
    refine (hmul.trans (mul_le_mul_of_nonneg_right hAk_le hx₀_gap)).trans_eq ?_
    rw [normL_id]; field_simp [hA.ne', hS_pos.ne']; ring
  have hinf := le_add_mul_distL_sq_of_forall hΩ (by positivity) hfor
  refine hinf.trans_eq ?_; field_simp [hA.ne', hS_pos.ne']; ring

end ExistingPPA

end Papers.arxiv_2412_09077
