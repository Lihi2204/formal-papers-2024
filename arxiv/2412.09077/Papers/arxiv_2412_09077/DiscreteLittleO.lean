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

public import Papers.arxiv_2412_09077.DiscreteSPPA

import Papers.arxiv_2412_09077.Auxiliary

/-!
# Sublinear $o(1 / A_k)$ Convergence Rates for Discrete SPPA

This module formalizes the $o(1 / A_k)$ asymptotic convergence results from Section 3 of
Yuan–Zhang (`arXiv:2412.09077v1`), together with a sharp counterexample for the damping lower
bound `c_k ≥ a_k / 2`:

1. `Papers.arxiv_2412_09077.counterexample_sppa_littleO_without_c_ge_half_a`: explicit 1D
   counterexample showing that `c_k ≥ a_k / 2` cannot be dropped in the linear-growth $o(1 / A_k)$
   theorem.
2. `Papers.arxiv_2412_09077.sppa_tendsto_zero_of_linear_growth`: $o(1 / A_k)$ convergence when
   `a_k ≥ γ A_k` for some `γ > 0` and `c_k ≥ a_k / 2`.
3. `Papers.arxiv_2412_09077.sppa_tendsto_zero_of_sublinear_b`: $o(1 / A_k)$ convergence for
   sublinear `b_k` (`k / b_k → β > 1`).

## Main declarations

* `Papers.arxiv_2412_09077.counterexample_sppa_littleO_without_c_ge_half_a`: necessity of
  `c_k ≥ a_k / 2` in the linear-growth $o(1 / A_k)$ rate theorem.
* `Papers.arxiv_2412_09077.sppa_tendsto_zero_of_linear_growth`: $o(1 / A_k)$ convergence rate
  under linear growth `a_k ≥ γ A_k`.
* `Papers.arxiv_2412_09077.sppa_tendsto_zero_of_sublinear_b`: $o(1 / A_k)$ convergence rate
  for sublinear `b_k` (`k / b_k → β > 1`).

## Source correspondence

* Section 3 of `arXiv:2412.09077v1` (`Manuscript.tex`, lines 515–534):
  `Papers.arxiv_2412_09077.counterexample_sppa_littleO_without_c_ge_half_a`,
  `Papers.arxiv_2412_09077.sppa_tendsto_zero_of_linear_growth`.
* Section 3 of `arXiv:2412.09077v1` (`Manuscript.tex`, lines 537–638):
  `Papers.arxiv_2412_09077.sppa_tendsto_zero_of_sublinear_b`.

## Formalization Notes

* `\label{thm:oediscreterate}` (Section 3, lines 515–527) omits the standing condition
  `c_k ≥ a_k / 2` from `\eqref{eq:discretecondition}`; without it, `A_k [f(x_k) - f^*]` need not
  converge to `0` (`Papers.arxiv_2412_09077.counterexample_sppa_littleO_without_c_ge_half_a`).
  Adding `c_k ≥ a_k / 2` recovers the conclusion
  (`Papers.arxiv_2412_09077.sppa_tendsto_zero_of_linear_growth`).
-/

public section

noncomputable section

open Filter Finset Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2412_09077

section LittleORates

/-- **Counterexample showing `c_k ≥ a_k / 2` cannot be omitted in the linear-growth `o(1 / A_k)`
theorem.** On `H = ℝ` with `L = id`, `f(x) = x² / 2`, `x₀ = 1`, `a_k = 10`, `b_k = 1`,
`A_k = 10`, `c_k = 1`, `d = 1 / 2`, and `γ = 1`, all literal hypotheses hold except `c_k ≥ a_k / 2`,
while `A_k (f(x_k) - f^*) ≥ 20 / 9` for every `k ≥ 1` and hence fails to converge to `0`. -/
theorem counterexample_sppa_littleO_without_c_ge_half_a :
    let L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let f : ℝ → EReal := fun x ↦ ((x ^ 2 / 2 : ℝ) : EReal)
    let x₀ : ℝ := 1
    let a : ℕ → ℝ := fun _ ↦ 10
    let b : ℕ → ℝ := fun _ ↦ 1
    let c : ℕ → ℝ := fun _ ↦ 1
    let A : ℕ → ℝ := fun k ↦ a k * b k
    let d : ℝ := 1 / 2
    let γ : ℝ := 1
    IsPosDefOp L ∧ IsClosedProperConvex f ∧ (minimizerSet f).Nonempty ∧ f x₀ ≠ ⊤ ∧
      IsSPPAParamSeq a b c ∧ (∀ k, A k = a k * b k) ∧ d ∈ Set.Ioo 0 1 ∧
      (∀ k, 0 ≤ A (k + 1) - A k) ∧ (∀ k, A (k + 1) - A k ≤ d * a k) ∧
      0 < γ ∧ (∀ k, γ * A k ≤ a k) ∧
      ¬ Tendsto (fun k ↦ A k * ((f (sppaX L f a b c x₀ k)).toReal - minValue f)) atTop (𝓝 0) := by
  intro L f x₀ a b c A d γ
  have hL : IsPosDefOp L := isPosDefOp_id
  have hf : IsClosedProperConvex f :=
    isClosedProperConvex_coe ((continuous_pow 2).div_const 2)
      ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ by
        simp only [smul_eq_mul]
        nlinarith [sq_nonneg (x - y), mul_nonneg hs ht]⟩
  have h0_min : (0 : ℝ) ∈ minimizerSet f := by
    rw [mem_minimizerSet_iff]
    intro y
    change (((0 : ℝ) ^ 2 / 2 : ℝ) : EReal) ≤ ((y ^ 2 / 2 : ℝ) : EReal)
    rw [EReal.coe_le_coe_iff]
    norm_num; positivity
  have hΩ : (minimizerSet f).Nonempty := ⟨0, h0_min⟩
  have hmin0 : minValue f = 0 := by
    rw [← minimizer_toReal_eq_minValue h0_min]
    simp [f]
  have hx₀ : f x₀ ≠ ⊤ := EReal.coe_ne_top _
  have hparam : IsSPPAParamSeq a b c := by
    rw [isSPPAParamSeq_iff]
    exact ⟨by norm_num [a], by norm_num [b], fun _ _ ↦ ⟨by norm_num [a], by norm_num [b]⟩,
      fun _ ↦ by norm_num [c]⟩
  set x := sppaX L f a b c x₀
  set z := sppaZ L f a b c x₀
  have hstep : ∀ k, x (k + 1) = (1 / 3 : ℝ) * (x k + z k) ∧
      z (k + 1) = -(10 / 3 : ℝ) * x k - (7 / 3 : ℝ) * z k := fun k ↦ by
    have hxt : sppaXtilde L f a b c x₀ k = (1 / 2 : ℝ) * (z k + x k) := by
      rw [sppaXtilde_def]
      simp only [b, smul_eq_mul]
      ring
    have hx_next : (1 / 3 : ℝ) * (x k + z k) = x (k + 1) := by
      rw [show x (k + 1) = sppaX L f a b c x₀ (k + 1) from rfl, sppaX_succ,
        eq_precondProx_iff_mem_subdifferential hL hf (by norm_num [b, c]),
        hxt, TauCeti.mem_subdifferential_coe_iff]
      intro y
      simp only [b, c, innerₗ_apply_apply, Real.inner_apply, L, ContinuousLinearMap.id_apply,
        smul_eq_mul]
      nlinarith [sq_nonneg (y - (1 / 3 : ℝ) * (x k + z k))]
    have hz_next : z (k + 1) = -(10 / 3 : ℝ) * x k - (7 / 3 : ℝ) * z k := by
      rw [show z (k + 1) = sppaZ L f a b c x₀ (k + 1) from rfl, sppaZ_succ,
        show sppaX L f a b c x₀ (k + 1) = x (k + 1) from rfl, ← hx_next, hxt]
      simp only [a, b, c, smul_eq_mul]
      ring
    exact ⟨hx_next.symm, hz_next⟩
  have hx0_eq : x 0 = 1 := sppaX_zero L f a b c x₀
  have hz0_eq : z 0 = 1 := sppaZ_zero L f a b c x₀
  have hx1_eq : x 1 = 2 / 3 := by linarith [(hstep 0).1, hx0_eq, hz0_eq]
  have hz1_eq : z 1 = -17 / 3 := by linarith [(hstep 0).2, hx0_eq, hz0_eq]
  have hx2_eq : x 2 = -5 / 3 := by linarith [(hstep 1).1, hx1_eq, hz1_eq]
  have hrec : ∀ k, x (k + 2) = -2 * x (k + 1) - (1 / 3 : ℝ) * x k := fun k ↦ by
    have h1 := (hstep k).1
    have h2 := (hstep k).2
    have h3 := (hstep (k + 1)).1
    linarith
  let s : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ (k + 1) * x k
  have hs_ge : ∀ k ≥ 1, (2 / 3 : ℝ) ≤ s k ∧ s k ≤ s (k + 1) := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero =>
      simp only [Nat.zero_add, s, hx1_eq, hx2_eq]
      norm_num
    | succ m ih =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      obtain ⟨hlow, hmono⟩ := ih hm1
      refine ⟨hlow.trans hmono, ?_⟩
      have hsm : s (m + 3) = 2 * s (m + 2) - (1 / 3 : ℝ) * s (m + 1) := by
        simp only [s]
        have hr := hrec (m + 1)
        rw [show m + 1 + 2 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega] at hr
        rw [hr]
        rw [show m + 3 + 1 = (m + 1 + 1) + 2 by omega,
          show m + 2 + 1 = (m + 1 + 1) + 1 by omega, pow_add, pow_add]
        ring
      linarith
  refine ⟨hL, hf, hΩ, hx₀, hparam, fun _ ↦ rfl, ⟨by norm_num [d], by norm_num [d]⟩,
    fun _ ↦ by norm_num [A, a, b], fun _ ↦ by norm_num [A, a, b, d], by norm_num [γ],
    fun _ ↦ by norm_num [A, a, b, γ], fun hlim ↦ ?_⟩
  have hge : ∀ k ≥ 1, (20 / 9 : ℝ) ≤ A k * ((f (x k)).toReal - minValue f) := fun k hk ↦ by
    have hsk := (hs_ge k hk).1
    have hx_sq : (2 / 3 : ℝ) ^ 2 ≤ x k ^ 2 := by
      have hsq : (2 / 3 : ℝ) ^ 2 ≤ s k ^ 2 := pow_le_pow_left₀ (by norm_num) hsk 2
      have hpow2 : ((-1 : ℝ) ^ (k + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hs_sq : s k ^ 2 = x k ^ 2 := by simp only [s, mul_pow, hpow2, one_mul]
      linarith
    rw [hmin0, sub_zero]; dsimp only [A, a, b, f]; rw [EReal.toReal_coe]; linarith
  have hle0 := ge_of_tendsto hlim ((eventually_ge_atTop 1).mono hge)
  norm_num at hle0

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Sub-`o(1 / A_k)` convergence rate of SPPA under linear growth `a_k ≥ γ A_k`.** Under
`hL : IsPosDefOp L`, `hf : IsClosedProperConvex f`, nonempty minimizer set, `f x₀ ≠ ⊤`,
`hparam : IsSPPAParamSeq a b c`, `A k = a k * b k`, `d ∈ (0, 1)`, `0 ≤ A (k + 1) - A k ≤ d * a k`,
`a k / 2 ≤ c k` (repaired condition), `0 < γ`, and `γ * A k ≤ a k`,
`A k * ((f (sppaX L f a b c x₀ k)).toReal - minValue f) → 0` as `k → ∞`. -/
theorem sppa_tendsto_zero_of_linear_growth {L : H →L[ℝ] H} {f : H → EReal}
    (hL : IsPosDefOp L) (hf : IsClosedProperConvex f) (hΩ : (minimizerSet f).Nonempty)
    {a b c A : ℕ → ℝ} (hparam : IsSPPAParamSeq a b c) (hA : ∀ k, A k = a k * b k)
    {d : ℝ} (hd : d ∈ Set.Ioo 0 1) (hA_mono : ∀ k, 0 ≤ A (k + 1) - A k)
    (hA_le : ∀ k, A (k + 1) - A k ≤ d * a k) (hc_ge : ∀ k, a k / 2 ≤ c k)
    {γ : ℝ} (hγ : 0 < γ) (ha_ge : ∀ k, γ * A k ≤ a k) {x₀ : H} (hx₀ : f x₀ ≠ ⊤) :
    Tendsto (fun k ↦ A k * ((f (sppaX L f a b c x₀ k)).toReal - minValue f)) atTop (𝓝 0) := by
  have ⟨xStar, hxStar⟩ := hΩ
  have hA_le_a : ∀ k, A (k + 1) - A k ≤ a k := fun k ↦
    (hA_le k).trans (mul_le_of_le_one_left (hparam.a_nonneg k) hd.2.le)
  have hsum_inner := summable_and_tsum_sppa_inner_le hL hf hparam hA hA_mono hA_le_a hc_ge hx₀
    hxStar
  have h1d_pos : 0 < 1 - d := sub_pos.2 hd.2
  have hdom : Summable (fun k ↦ (1 - d) * (a k * ((f (sppaX L f a b c x₀ (k + 1))).toReal -
      minValue f))) := by
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hsum_inner.1
    · exact mul_nonneg h1d_pos.le (mul_nonneg (hparam.a_nonneg k)
        (sub_minValue_nonneg hf.isProper hΩ
          (apply_sppaX_succ_ne_top (a := a) hL hf x₀ (hparam.b_nonneg k) (hparam.c_pos k))))
    · have hmem := sppaSubgrad_mem_subdifferential (a := a) hL hf x₀ (hparam.b_nonneg k)
        (hparam.c_pos k)
      have hsub := toReal_sub_toReal_le_inner_of_mem_subdifferential hmem
        (minimizer_apply_ne_top hf.isProper hxStar)
      rw [minimizer_toReal_eq_minValue hxStar] at hsub
      have hgap : 0 ≤ (f (sppaX L f a b c x₀ (k + 1))).toReal - minValue f :=
        sub_minValue_nonneg hf.isProper hΩ
          (apply_sppaX_succ_ne_top (a := a) hL hf x₀ (hparam.b_nonneg k) (hparam.c_pos k))
      have hcoef : (1 - d) * a k ≤ a k + A k - A (k + 1) := by linarith [hA_le k]
      have h1 : (1 - d) * a k * ((f (sppaX L f a b c x₀ (k + 1))).toReal - minValue f) ≤
          (a k + A k - A (k + 1)) * ((f (sppaX L f a b c x₀ (k + 1))).toReal - minValue f) :=
        mul_le_mul_of_nonneg_right hcoef hgap
      have h2 : (a k + A k - A (k + 1)) *
            ((f (sppaX L f a b c x₀ (k + 1))).toReal - minValue f) ≤
          (a k + A k - A (k + 1)) *
            ⟪sppaSubgrad L f a b c x₀ k, sppaX L f a b c x₀ (k + 1) - xStar⟫_ℝ :=
        mul_le_mul_of_nonneg_left hsub (by linarith [hA_le_a k])
      linarith
  have ha_lim : Tendsto (fun k ↦ a k * ((f (sppaX L f a b c x₀ (k + 1))).toReal - minValue f))
      atTop (𝓝 0) := by
    have hsum_a : Summable
        (fun k ↦ a k * ((f (sppaX L f a b c x₀ (k + 1))).toReal - minValue f)) := by
      refine (hdom.mul_left (1 - d)⁻¹).congr fun k ↦ ?_
      rw [← mul_assoc, inv_mul_cancel₀ h1d_pos.ne', one_mul]
    exact hsum_a.tendsto_atTop_zero
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [mul_zero] using ha_lim.const_mul (γ⁻¹ + d)) (fun k ↦ ?_) (fun k ↦ ?_)
  · have hAk1_nn : 0 ≤ A (k + 1) := by
      rw [hA (k + 1)]
      exact mul_nonneg (hparam.a_nonneg (k + 1)) (hparam.b_nonneg (k + 1))
    exact mul_nonneg hAk1_nn (sub_minValue_nonneg hf.isProper hΩ
      (apply_sppaX_succ_ne_top (a := a) hL hf x₀ (hparam.b_nonneg k) (hparam.c_pos k)))
  · have hAk_le : A k ≤ γ⁻¹ * a k := by
      have hm := mul_le_mul_of_nonneg_left (ha_ge k) (inv_nonneg.2 hγ.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul] at hm
    have hAk1_le : A (k + 1) ≤ (γ⁻¹ + d) * a k := by linarith [hA_le k]
    have hgap : 0 ≤ (f (sppaX L f a b c x₀ (k + 1))).toReal - minValue f :=
      sub_minValue_nonneg hf.isProper hΩ
        (apply_sppaX_succ_ne_top (a := a) hL hf x₀ (hparam.b_nonneg k) (hparam.c_pos k))
    have hmul := mul_le_mul_of_nonneg_right hAk1_le hgap
    simpa only [sppaX_succ, mul_assoc] using hmul

private lemma sppa_G_succ_sub_le {L : H →L[ℝ] H} {f : H → EReal}
    (hL : IsPosDefOp L) (hf : IsClosedProperConvex f) {a b c : ℕ → ℝ}
    (hparam : IsSPPAParamSeq a b c) (x₀ xStar : H)
    {k : ℕ} (hk : 1 ≤ k) (hxk : f (sppaX L f a b c x₀ k) ≠ ⊤) :
    let x := sppaX L f a b c x₀
    let z := sppaZ L f a b c x₀
    let g := sppaSubgrad L f a b c x₀ k
    let G : ℕ → ℝ := fun n ↦ c n * ((f (x n)).toReal - (f xStar).toReal) +
      (1 / 2 : ℝ) * normL L (x n - xStar) ^ 2 - innerL L (x n - xStar) (z n - xStar)
    G (k + 1) - G k ≤ -(b k + 1 / 2) * normL L (x (k + 1) - x k) ^ 2 +
      a k * ⟪g, x (k + 1) - xStar⟫_ℝ +
      (c (k + 1) - c k) * ((f (x (k + 1))).toReal - (f xStar).toReal) := by
  intro x z g G
  have hb : 0 < b k := hparam.b_pos_of_pos hk
  have hc : 0 < c k := hparam.c_pos k
  have hg_mem := sppaSubgrad_mem_subdifferential (a := a) hL hf x₀ hb.le hc
  have hc_mul : c k * ((f (x (k + 1))).toReal - (f (x k)).toReal) ≤
      c k * ⟪g, x (k + 1) - x k⟫_ℝ :=
    mul_le_mul_of_nonneg_left (toReal_sub_toReal_le_inner_of_mem_subdifferential hg_mem hxk) hc.le
  have hnorm_diff := half_normL_sub_sq_sub_eq_sub hL.isPositive (x (k + 1)) (x k) xStar
  have hz_eq : z k - xStar =
      b k • (x (k + 1) - x k) + c k • posDefInv L hL g + (x (k + 1) - xStar) := by
    have hz0 := sppaZ_eq hL f a b c x₀ hb.le hc
    change z k = b k • (x (k + 1) - x k) + c k • posDefInv L hL g + x (k + 1) at hz0
    rw [hz0]; abel
  have hi1 : innerL L (x (k + 1) - xStar) (z (k + 1) - z k) =
      -a k * ⟪g, x (k + 1) - xStar⟫_ℝ := by
    rw [sppaZ_succ_sub_eq hL f a b c x₀ k, innerL_smul_right, innerL_posDefInv_right,
      real_inner_comm]
  have hi2 : innerL L (x (k + 1) - x k) (z k - xStar) =
      b k * normL L (x (k + 1) - x k) ^ 2 + c k * ⟪g, x (k + 1) - x k⟫_ℝ +
        innerL L (x (k + 1) - x k) (x (k + 1) - xStar) := by
    rw [hz_eq, innerL_add_right, innerL_add_right, innerL_smul_right, innerL_smul_right,
      innerL_posDefInv_right, normL_sq_eq_innerL hL.isPositive, real_inner_comm (x (k + 1) - x k) g]
  have hinner_split :
      innerL L (x (k + 1) - xStar) (z (k + 1) - xStar) - innerL L (x k - xStar) (z k - xStar) =
        innerL L (x (k + 1) - xStar) (z (k + 1) - z k) +
          innerL L (x (k + 1) - x k) (z k - xStar) := by
    have h1 : innerL L (x (k + 1) - xStar) (z (k + 1) - xStar) =
        innerL L (x (k + 1) - xStar) (z (k + 1) - z k) +
          innerL L (x (k + 1) - xStar) (z k - xStar) := by
      rw [← innerL_add_right]; congr 1; abel
    have h2 : innerL L (x (k + 1) - xStar) (z k - xStar) -
        innerL L (x k - xStar) (z k - xStar) =
        innerL L (x (k + 1) - x k) (z k - xStar) := by
      rw [← innerL_sub_left]; congr 1; abel
    linarith
  have hG_split : G (k + 1) - G k =
      (c (k + 1) - c k) * ((f (x (k + 1))).toReal - (f xStar).toReal) +
        c k * ((f (x (k + 1))).toReal - (f (x k)).toReal) +
        ((1 / 2 : ℝ) * normL L (x (k + 1) - xStar) ^ 2 - (1 / 2 : ℝ) * normL L (x k - xStar) ^ 2) -
        (innerL L (x (k + 1) - xStar) (z (k + 1) - xStar) -
          innerL L (x k - xStar) (z k - xStar)) := by
    simp only [G]; ring
  linarith [hG_split, hc_mul, hnorm_diff, hinner_split, hi1, hi2]

private lemma sppa_sublinear_b_E_alpha {L : H →L[ℝ] H} {f : H → EReal}
    (hL : IsPosDefOp L) (hf : IsClosedProperConvex f) {a b c A : ℕ → ℝ}
    (hparam : IsSPPAParamSeq a b c) (hA : ∀ k, A k = a k * b k)
    {d M : ℝ} (hd : d ∈ Set.Ioo 0 1) (hM_nn : 0 ≤ M)
    (hA_mono : ∀ k, 0 ≤ A (k + 1) - A k) (hA_le : ∀ k, A (k + 1) - A k ≤ d * a k)
    (hc_diff_le : ∀ k ≥ 1, c (k + 1) - c k ≤ M * a k)
    {x₀ xStar : H} (hxStar : xStar ∈ minimizerSet f) (hx₀ : f x₀ ≠ ⊤)
    {K₁ : ℕ} (hK₁ : 1 ≤ K₁) (hc_ge : ∀ k ≥ K₁, a k / 2 ≤ c k) :
    let x := sppaX L f a b c x₀
    let z := sppaZ L f a b c x₀
    let α : ℝ := (1 - d) / (2 * (1 + M))
    let E := discreteLyapunov L f A x z xStar
    let G : ℕ → ℝ := fun k ↦ c k * ((f (x k)).toReal - (f xStar).toReal) +
      (1 / 2 : ℝ) * normL L (x k - xStar) ^ 2 - innerL L (x k - xStar) (z k - xStar)
    let Eα : ℕ → ℝ := fun k ↦ E k + α * G k
    (∃ L_Eα : ℝ, Tendsto Eα atTop (𝓝 L_Eα)) ∧
      Summable (fun k ↦ (b k + 1 / 2) * normL L (x (k + 1) - x k) ^ 2) := by
  intro x z α E G Eα
  have hx_fin := sppaX_ne_top_of_param hL hf hparam hx₀
  have hfStar := minimizer_apply_ne_top hf.isProper hxStar
  have hmin_eq := minimizer_toReal_eq_minValue hxStar
  have hAk_nn : ∀ k, 0 ≤ A k := fun k ↦ by
    rw [hA k]; exact mul_nonneg (hparam.a_nonneg k) (hparam.b_nonneg k)
  have hgap_nn : ∀ k, 0 ≤ (f (x k)).toReal - (f xStar).toReal := fun k ↦ by
    rw [hmin_eq]; exact sub_minValue_nonneg hf.isProper ⟨xStar, hxStar⟩ (hx_fin k)
  have hinner_nn : ∀ k, 0 ≤ ⟪sppaSubgrad L f a b c x₀ k, x (k + 1) - xStar⟫_ℝ := fun k ↦ by
    have hmem := sppaSubgrad_mem_subdifferential (a := a) hL hf x₀ (hparam.b_nonneg k)
      (hparam.c_pos k)
    exact (hgap_nn (k + 1)).trans (toReal_sub_toReal_le_inner_of_mem_subdifferential hmem hfStar)
  have h1d : 0 < 1 - d := sub_pos.2 hd.2
  have hα_pos : 0 < α := div_pos h1d (by positivity)
  have hα_lt1 : α < 1 := by
    have h1 : α < 1 - d := (div_lt_iff₀ (by positivity)).2 (by nlinarith)
    linarith [hd.1]
  have hEα_eq : ∀ k, Eα k = (A k + α * c k) * ((f (x k)).toReal - (f xStar).toReal) +
      ((α - α ^ 2) / 2) * normL L (x k - xStar) ^ 2 +
      (1 / 2 : ℝ) * normL L (z k - xStar - α • (x k - xStar)) ^ 2 := fun k ↦ by
    have hmix := lyapunov_mixed_quad_eq hL.isPositive α (x k - xStar) (z k - xStar)
    simp only [Eα, E, discreteLyapunov_def, G]; linarith
  have hEα_nn : ∀ k, 0 ≤ Eα k := fun k ↦ by
    rw [hEα_eq k]
    exact add_nonneg (add_nonneg (mul_nonneg (add_nonneg (hAk_nn k)
      (mul_nonneg hα_pos.le (hparam.c_pos k).le)) (hgap_nn k))
      (mul_nonneg (by nlinarith) (sq_nonneg _))) (by positivity)
  have hEα_step : ∀ k ≥ K₁, α * (b k + 1 / 2) * normL L (x (k + 1) - x k) ^ 2 ≤
      Eα k - Eα (k + 1) := fun k hk ↦ by
    have hk1 : 1 ≤ k := hK₁.trans hk
    have hEs := discreteLyapunov_succ_sub_le hL hf x₀ hxStar (hparam.a_nonneg k)
      (hparam.b_nonneg k) (hparam.c_pos k) (hA k) (hA_mono k) (hx_fin k)
    have hGs := sppa_G_succ_sub_le hL hf hparam x₀ xStar hk1 (hx_fin k)
    change E (k + 1) - E k ≤ _ at hEs; change G (k + 1) - G k ≤ _ at hGs
    have hnorm_c : (-a k * c k + a k ^ 2 / 2) *
        normL (posDefInv L hL) (sppaSubgrad L f a b c x₀ k) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by nlinarith [hc_ge k hk, hparam.a_nonneg k]) (sq_nonneg _)
    have hcc : α * (c (k + 1) - c k) * ((f (x (k + 1))).toReal - (f xStar).toReal) ≤
        (α * M * a k) * ((f (x (k + 1))).toReal - (f xStar).toReal) :=
      mul_le_mul_of_nonneg_right (by nlinarith [hc_diff_le k hk1, hα_pos]) (hgap_nn (k + 1))
    have hgap_inner : (α * M * a k) * ((f (x (k + 1))).toReal - (f xStar).toReal) ≤
        (α * M * a k) * ⟪sppaSubgrad L f a b c x₀ k, x (k + 1) - xStar⟫_ℝ := by
      have hmem := sppaSubgrad_mem_subdifferential (a := a) hL hf x₀ (hparam.b_nonneg k)
        (hparam.c_pos k)
      exact mul_le_mul_of_nonneg_left
        (toReal_sub_toReal_le_inner_of_mem_subdifferential hmem hfStar)
        (mul_nonneg (mul_nonneg hα_pos.le hM_nn) (hparam.a_nonneg k))
    have hcoef_le : A (k + 1) - A k - a k + α * a k + α * M * a k ≤ 0 := by
      have hαM : α * (1 + M) = (1 - d) / 2 := by
        dsimp only [α]; field_simp [(by positivity : 1 + M ≠ 0)]
      nlinarith [hA_le k, hparam.a_nonneg k]
    have hinner_tot :
        (A (k + 1) - A k - a k) * ⟪sppaSubgrad L f a b c x₀ k, x (k + 1) - xStar⟫_ℝ +
          α * (a k * ⟪sppaSubgrad L f a b c x₀ k, x (k + 1) - xStar⟫_ℝ) +
          (α * M * a k) * ⟪sppaSubgrad L f a b c x₀ k, x (k + 1) - xStar⟫_ℝ ≤ 0 := by
      rw [show (A (k + 1) - A k - a k) * ⟪sppaSubgrad L f a b c x₀ k, x (k + 1) - xStar⟫_ℝ +
          α * (a k * ⟪sppaSubgrad L f a b c x₀ k, x (k + 1) - xStar⟫_ℝ) +
          (α * M * a k) * ⟪sppaSubgrad L f a b c x₀ k, x (k + 1) - xStar⟫_ℝ =
          (A (k + 1) - A k - a k + α * a k + α * M * a k) *
            ⟪sppaSubgrad L f a b c x₀ k, x (k + 1) - xStar⟫_ℝ by ring]
      exact mul_nonpos_of_nonpos_of_nonneg hcoef_le (hinner_nn k)
    have hG_mul := mul_le_mul_of_nonneg_left hGs hα_pos.le
    have hEα_diff : Eα (k + 1) - Eα k = (E (k + 1) - E k) + α * (G (k + 1) - G k) := by
      simp only [Eα]; ring
    linarith [hEα_diff, hEs, hG_mul, hnorm_c, hcc, hgap_inner, hinner_tot]
  have hanti := antitoneFrom_and_summable_of_le_sub_succ (fun k _ ↦ hEα_nn k)
    (fun k _ ↦ mul_nonneg (mul_nonneg hα_pos.le (by linarith [hparam.b_nonneg k])) (sq_nonneg _))
    hEα_step
  obtain ⟨L_Eα, _, hEα_lim⟩ := hanti.2.1
  exact ⟨⟨L_Eα, hEα_lim⟩, (hanti.2.2.1.mul_left α⁻¹).congr fun k ↦ by
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul]⟩

private lemma summable_of_nonneg_of_le_eventually' {f g : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n) (hfg : ∀ᶠ n in atTop, f n ≤ g n) (hg : Summable g) : Summable f := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hfg
  exact (summable_nat_add_iff N).1 (Summable.of_nonneg_of_le (fun k ↦ hf (k + N))
    (fun k ↦ hN (k + N) (Nat.le_add_left N k)) ((summable_nat_add_iff N).2 hg))

private lemma sppa_sublinear_b_Hseq_div_summable {L : H →L[ℝ] H} {f : H → EReal}
    (hL : IsPosDefOp L) (hf : IsClosedProperConvex f) {a b c A : ℕ → ℝ}
    (hparam : IsSPPAParamSeq a b c) (hA : ∀ k, A k = a k * b k)
    {d β γ₂ : ℝ} (hd : d ∈ Set.Ioo 0 1) (hβ : 1 < β)
    (hA_le : ∀ k, A (k + 1) - A k ≤ d * a k)
    (hb_div_k_lim : Tendsto (fun k : ℕ ↦ b k / (k : ℝ)) atTop (𝓝 β⁻¹))
    {x₀ xStar : H} (hxStar : xStar ∈ minimizerSet f)
    {K₁ : ℕ} (hK₁ : 1 ≤ K₁) (hc_le : ∀ k ≥ K₁, c k ≤ γ₂ * a k)
    (hsum_inner : Summable (fun k ↦ a k * ⟪sppaSubgrad L f a b c x₀ k,
      sppaX L f a b c x₀ (k + 1) - xStar⟫_ℝ))
    (hsum_grad : Summable (fun k ↦ a k ^ 2 *
      normL (posDefInv L hL) (sppaSubgrad L f a b c x₀ k) ^ 2))
    (hsum_vel : Summable (fun k ↦ (b k + 1 / 2) *
      normL L (sppaX L f a b c x₀ (k + 1) - sppaX L f a b c x₀ k) ^ 2)) :
    let x := sppaX L f a b c x₀
    let g := sppaSubgrad L f a b c x₀
    let v : ℕ → H := fun k ↦ (b k + 1) • (x (k + 1) - x k) + c k • posDefInv L hL (g k)
    Summable (fun k ↦ (A k * ((f (x k)).toReal - minValue f) +
      (1 / 2 : ℝ) * normL L (v k) ^ 2) / ((k : ℝ) + 1)) := by
  intro x g v
  have hfStar := minimizer_apply_ne_top hf.isProper hxStar
  have hmin_eq := minimizer_toReal_eq_minValue hxStar
  have hAk_nn : ∀ k, 0 ≤ A k := fun k ↦ by
    rw [hA k]; exact mul_nonneg (hparam.a_nonneg k) (hparam.b_nonneg k)
  have hgap_nn : ∀ k ≥ 1, 0 ≤ (f (x k)).toReal - minValue f := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact sub_minValue_nonneg hf.isProper ⟨xStar, hxStar⟩
      (apply_sppaX_succ_ne_top (a := a) hL hf x₀ (hparam.b_nonneg m) (hparam.c_pos m))
  have hkb_inv := hb_div_k_lim.eventually (Metric.ball_mem_nhds β⁻¹ (by norm_num : (0 : ℝ) < 1 / 2))
  have hsum_A_div : Summable (fun k ↦ A (k + 1) * ((f (x (k + 1))).toReal - minValue f) /
      ((k : ℝ) + 1)) := by
    have h1 : ∀ᶠ k in atTop, A (k + 1) * ((f (x (k + 1))).toReal - minValue f) / ((k : ℝ) + 1) ≤
        (β⁻¹ + 1) * (a k * ⟪g k, x (k + 1) - xStar⟫_ℝ) := by
      filter_upwards [eventually_ge_atTop 1, hkb_inv] with k hk hball
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hb_le : b k / (k : ℝ) ≤ β⁻¹ + 1 / 2 := by rw [Real.dist_eq, abs_lt] at hball; linarith
      have hAk1_le : A (k + 1) / ((k : ℝ) + 1) ≤ (β⁻¹ + 1) * a k := by
        have hAk_eq := hA k
        have hAk1_le' : A (k + 1) ≤ (b k + d) * a k := by linarith [hA_le k]
        have hbk_le : (b k + d) / ((k : ℝ) + 1) ≤ β⁻¹ + 1 := by
          rw [div_le_iff₀ hk1_pos]
          have hbk1 := (div_le_iff₀ hk_pos).1 hb_le
          have h1d' : d ≤ 1 := hd.2.le
          nlinarith [(by positivity : 0 ≤ β⁻¹)]
        calc A (k + 1) / ((k : ℝ) + 1)
            ≤ ((b k + d) * a k) / ((k : ℝ) + 1) := div_le_div_of_nonneg_right hAk1_le' hk1_pos.le
          _ = ((b k + d) / ((k : ℝ) + 1)) * a k := by ring
          _ ≤ (β⁻¹ + 1) * a k := mul_le_mul_of_nonneg_right hbk_le (hparam.a_nonneg k)
      have hmem := sppaSubgrad_mem_subdifferential (a := a) hL hf x₀ (hparam.b_nonneg k)
        (hparam.c_pos k)
      have hsub := toReal_sub_toReal_le_inner_of_mem_subdifferential hmem hfStar
      rw [hmin_eq] at hsub
      have hgap1 := hgap_nn (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
      calc A (k + 1) * ((f (x (k + 1))).toReal - minValue f) / ((k : ℝ) + 1)
          = (A (k + 1) / ((k : ℝ) + 1)) * ((f (x (k + 1))).toReal - minValue f) := by ring
        _ ≤ ((β⁻¹ + 1) * a k) * ((f (x (k + 1))).toReal - minValue f) :=
            mul_le_mul_of_nonneg_right hAk1_le hgap1
        _ ≤ ((β⁻¹ + 1) * a k) * ⟪g k, x (k + 1) - xStar⟫_ℝ :=
            mul_le_mul_of_nonneg_left hsub (mul_nonneg (by positivity) (hparam.a_nonneg k))
        _ = (β⁻¹ + 1) * (a k * ⟪g k, x (k + 1) - xStar⟫_ℝ) := by ring
    exact summable_of_nonneg_of_le_eventually'
      (fun k ↦ div_nonneg (mul_nonneg (hAk_nn (k + 1))
        (hgap_nn (k + 1) (Nat.succ_le_succ (Nat.zero_le k)))) (by positivity))
      h1 (hsum_inner.mul_left (β⁻¹ + 1))
  have hsum_A_shift : Summable (fun k ↦ A k * ((f (x k)).toReal - minValue f) /
      ((k : ℝ) + 1)) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le
      (fun k ↦ div_nonneg (mul_nonneg (hAk_nn (k + 1))
        (hgap_nn (k + 1) (Nat.succ_le_succ (Nat.zero_le k)))) (by positivity))
      (fun k ↦ ?_) (hsum_A_div.mul_left 2)
    rw [show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring]
    have hfrac : ((k : ℝ) + 2)⁻¹ ≤ 2 * ((k : ℝ) + 1)⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc A (k + 1) * ((f (x (k + 1))).toReal - minValue f) / ((k : ℝ) + 2)
        = (A (k + 1) * ((f (x (k + 1))).toReal - minValue f)) * ((k : ℝ) + 2)⁻¹ :=
          div_eq_mul_inv _ _
      _ ≤ (A (k + 1) * ((f (x (k + 1))).toReal - minValue f)) * (2 * ((k : ℝ) + 1)⁻¹) :=
          mul_le_mul_of_nonneg_left hfrac
            (mul_nonneg (hAk_nn (k + 1)) (hgap_nn (k + 1) (Nat.succ_le_succ (Nat.zero_le k))))
      _ = 2 * (A (k + 1) * ((f (x (k + 1))).toReal - minValue f) / ((k : ℝ) + 1)) := by ring
  have hsum_v_div : Summable (fun k ↦ ((1 / 2 : ℝ) * normL L (v k) ^ 2) / ((k : ℝ) + 1)) := by
    have hv_bound : ∀ᶠ k : ℕ in atTop,
        ((1 / 2 : ℝ) * normL L (v k) ^ 2) / ((k : ℝ) + 1) ≤
          (2 * (β⁻¹ + 2)) * ((b k + 1 / 2) * normL L (x (k + 1) - x k) ^ 2) +
            γ₂ ^ 2 * (a k ^ 2 * normL (posDefInv L hL) (g k) ^ 2) := by
      filter_upwards [eventually_ge_atTop K₁, hkb_inv] with k hk hball
      have hk1 := hK₁.trans hk; have hbk_nn := hparam.b_nonneg k
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hpar := half_normL_add_sq_le hL.isPositive
        ((b k + 1) • (x (k + 1) - x k)) (c k • posDefInv L hL (g k))
      change (1 / 2 : ℝ) * normL L (v k) ^ 2 ≤ _ at hpar
      rw [normL_smul, normL_smul, abs_of_nonneg (by linarith),
        abs_of_nonneg (hparam.c_pos k).le, mul_pow, mul_pow, normL_posDefInv_apply hL] at hpar
      have hb_le : b k / (k : ℝ) ≤ β⁻¹ + 1 / 2 := by rw [Real.dist_eq, abs_lt] at hball; linarith
      have hcoeff1 : (b k + 1) ^ 2 / ((k : ℝ) + 1) ≤ (2 * (β⁻¹ + 2)) * (b k + 1 / 2) := by
        have hbk1 := (div_le_iff₀ hk_pos).1 hb_le
        have hdiv1 : (b k + 1) / ((k : ℝ) + 1) ≤ β⁻¹ + 2 :=
          (div_le_iff₀ hk1_pos).2 (by nlinarith [(by positivity : 0 ≤ β⁻¹)])
        calc (b k + 1) ^ 2 / ((k : ℝ) + 1) = ((b k + 1) / ((k : ℝ) + 1)) * (b k + 1) := by ring
          _ ≤ (β⁻¹ + 2) * (2 * (b k + 1 / 2)) :=
              mul_le_mul hdiv1 (by linarith) (by linarith) (by positivity)
          _ = (2 * (β⁻¹ + 2)) * (b k + 1 / 2) := by ring
      have hcoeff2 : c k ^ 2 / ((k : ℝ) + 1) ≤ γ₂ ^ 2 * a k ^ 2 := by
        have hsq : c k ^ 2 ≤ (γ₂ * a k) ^ 2 :=
          pow_le_pow_left₀ (hparam.c_pos k).le (hc_le k hk) 2
        calc c k ^ 2 / ((k : ℝ) + 1) ≤ c k ^ 2 := div_le_self (sq_nonneg _) (by linarith)
          _ ≤ γ₂ ^ 2 * a k ^ 2 := by linarith [show (γ₂ * a k) ^ 2 = γ₂ ^ 2 * a k ^ 2 by ring]
      calc ((1 / 2 : ℝ) * normL L (v k) ^ 2) / ((k : ℝ) + 1)
          ≤ ((b k + 1) ^ 2 * normL L (x (k + 1) - x k) ^ 2 +
              c k ^ 2 * normL (posDefInv L hL) (g k) ^ 2) / ((k : ℝ) + 1) :=
            div_le_div_of_nonneg_right hpar hk1_pos.le
        _ = ((b k + 1) ^ 2 / ((k : ℝ) + 1)) * normL L (x (k + 1) - x k) ^ 2 +
              (c k ^ 2 / ((k : ℝ) + 1)) * normL (posDefInv L hL) (g k) ^ 2 := by ring
        _ ≤ ((2 * (β⁻¹ + 2)) * (b k + 1 / 2)) * normL L (x (k + 1) - x k) ^ 2 +
              (γ₂ ^ 2 * a k ^ 2) * normL (posDefInv L hL) (g k) ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_right hcoeff1 (sq_nonneg _))
              (mul_le_mul_of_nonneg_right hcoeff2 (sq_nonneg _))
        _ = (2 * (β⁻¹ + 2)) * ((b k + 1 / 2) * normL L (x (k + 1) - x k) ^ 2) +
              γ₂ ^ 2 * (a k ^ 2 * normL (posDefInv L hL) (g k) ^ 2) := by ring
    exact summable_of_nonneg_of_le_eventually' (fun k ↦ div_nonneg (by positivity) (by positivity))
      hv_bound ((hsum_vel.mul_left (2 * (β⁻¹ + 2))).add (hsum_grad.mul_left (γ₂ ^ 2)))
  exact (hsum_A_shift.add hsum_v_div).congr fun k ↦ (add_div _ _ _).symm

/-- **Sub-`o(1 / A_k)` convergence rate of SPPA for sublinear `b_k` (`k / b_k → β > 1`).**
Under `hL : IsPosDefOp L`, `hf : IsClosedProperConvex f`, nonempty minimizer set, `f x₀ ≠ ⊤`,
`hparam : IsSPPAParamSeq a b c`, `A k = a k * b k`, `d ∈ (0, 1)`, `0 ≤ A (k + 1) - A k ≤ d * a k`,
`BddAbove (Set.range fun k : {k : ℕ // 1 ≤ k} ↦ (c (k.1 + 1) - c k.1) / a k.1)`,
`1 < β`, `Tendsto (fun k : ℕ ↦ (k : ℝ) / b k) atTop (𝓝 β)`, `1 / 2 < γ₁`, `0 < γ₂`, and
`∀ k ≥ K, γ₁ * a k ≤ c k ∧ c k ≤ γ₂ * a k`,
`A k * ((f (sppaX L f a b c x₀ k)).toReal - minValue f) → 0` as `k → ∞`. -/
theorem sppa_tendsto_zero_of_sublinear_b {L : H →L[ℝ] H} {f : H → EReal}
    (hL : IsPosDefOp L) (hf : IsClosedProperConvex f) (hΩ : (minimizerSet f).Nonempty)
    {a b c A : ℕ → ℝ} (hparam : IsSPPAParamSeq a b c) (hA : ∀ k, A k = a k * b k)
    {d : ℝ} (hd : d ∈ Set.Ioo 0 1) (hA_mono : ∀ k, 0 ≤ A (k + 1) - A k)
    (hA_le : ∀ k, A (k + 1) - A k ≤ d * a k)
    (hc_diff_bdd : BddAbove (Set.range fun k : {k : ℕ // 1 ≤ k} ↦ (c (k.1 + 1) - c k.1) / a k.1))
    {β : ℝ} (hβ : 1 < β) (hb_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) / b k) atTop (𝓝 β))
    {γ₁ γ₂ : ℝ} (hγ₁ : 1 / 2 < γ₁) (hγ₂ : 0 < γ₂)
    {K : ℕ} (hc_bounds : ∀ k ≥ K, γ₁ * a k ≤ c k ∧ c k ≤ γ₂ * a k)
    {x₀ : H} (hx₀ : f x₀ ≠ ⊤) :
    Tendsto (fun k ↦ A k * ((f (sppaX L f a b c x₀ k)).toReal - minValue f)) atTop (𝓝 0) := by
  have ⟨xStar, hxStar⟩ := hΩ
  set x := sppaX L f a b c x₀; set z := sppaZ L f a b c x₀; set g := sppaSubgrad L f a b c x₀
  set K₁ : ℕ := max K 1
  have hK₁ : 1 ≤ K₁ := le_max_right K 1
  have hx_fin := sppaX_ne_top_of_param hL hf hparam hx₀
  have hfStar := minimizer_apply_ne_top hf.isProper hxStar
  have hmin_eq := minimizer_toReal_eq_minValue hxStar
  have hAk_nn : ∀ k, 0 ≤ A k := fun k ↦ by
    rw [hA k]; exact mul_nonneg (hparam.a_nonneg k) (hparam.b_nonneg k)
  have hgap_nn : ∀ k, 0 ≤ (f (x k)).toReal - minValue f := fun k ↦
    sub_minValue_nonneg hf.isProper hΩ (hx_fin k)
  have hinner_nn : ∀ k, 0 ≤ ⟪g k, x (k + 1) - xStar⟫_ℝ := fun k ↦ by
    have hmem := sppaSubgrad_mem_subdifferential (a := a) hL hf x₀ (hparam.b_nonneg k)
      (hparam.c_pos k)
    have hsub := toReal_sub_toReal_le_inner_of_mem_subdifferential hmem hfStar
    rw [hmin_eq] at hsub
    exact (hgap_nn (k + 1)).trans hsub
  set E : ℕ → ℝ := discreteLyapunov L f A x z xStar
  have hE_step : ∀ k ≥ K₁, (1 - d) * a k * ⟪g k, x (k + 1) - xStar⟫_ℝ +
      (γ₁ - 1 / 2) * a k ^ 2 * normL (posDefInv L hL) (g k) ^ 2 ≤ E k - E (k + 1) := fun k hk ↦ by
    have hstep := discreteLyapunov_succ_sub_le hL hf x₀ hxStar (hparam.a_nonneg k)
      (hparam.b_nonneg k) (hparam.c_pos k) (hA k) (hA_mono k) (hx_fin k)
    have h1 : (1 - d) * a k * ⟪g k, x (k + 1) - xStar⟫_ℝ ≤
        (a k + A k - A (k + 1)) * ⟪g k, x (k + 1) - xStar⟫_ℝ :=
      mul_le_mul_of_nonneg_right (by linarith [hA_le k]) (hinner_nn k)
    have h1c := (hc_bounds k ((le_max_left K 1).trans hk)).1
    have h2 : (γ₁ - 1 / 2) * a k ^ 2 * normL (posDefInv L hL) (g k) ^ 2 ≤
        (a k * c k - a k ^ 2 / 2) * normL (posDefInv L hL) (g k) ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith [hparam.a_nonneg k]) (sq_nonneg _)
    change E (k + 1) - E k ≤ _ at hstep
    linarith
  have hE_anti := antitoneFrom_and_summable_of_le_sub_succ
    (fun k _ ↦ discreteLyapunov_nonneg (A := A) (x := x) (z := z) (k := k) L hf hxStar
      (hAk_nn k) (hx_fin k))
    (fun k _ ↦ add_nonneg (mul_nonneg (mul_nonneg (sub_pos.2 hd.2).le (hparam.a_nonneg k))
      (hinner_nn k)) (mul_nonneg (mul_nonneg (sub_pos.2 hγ₁).le (sq_nonneg _)) (sq_nonneg _)))
    hE_step
  obtain ⟨L_E, _, hE_lim⟩ := hE_anti.2.1
  have hsum_inner : Summable (fun k ↦ a k * ⟪g k, x (k + 1) - xStar⟫_ℝ) := by
    have hsub := Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (mul_nonneg (sub_pos.2 hd.2).le (hparam.a_nonneg k)) (hinner_nn k))
      (fun k ↦ le_add_of_nonneg_right (mul_nonneg (mul_nonneg (sub_pos.2 hγ₁).le (sq_nonneg _))
        (sq_nonneg _))) hE_anti.2.2.1
    exact (hsub.mul_left (1 - d)⁻¹).congr fun k ↦ by
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (sub_pos.2 hd.2).ne', one_mul]
  have hsum_grad : Summable (fun k ↦ a k ^ 2 * normL (posDefInv L hL) (g k) ^ 2) := by
    have hsub := Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (mul_nonneg (sub_pos.2 hγ₁).le (sq_nonneg _)) (sq_nonneg _))
      (fun k ↦ le_add_of_nonneg_left (mul_nonneg (mul_nonneg (sub_pos.2 hd.2).le
        (hparam.a_nonneg k)) (hinner_nn k))) hE_anti.2.2.1
    exact (hsub.mul_left (γ₁ - 1 / 2)⁻¹).congr fun k ↦ by
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (sub_pos.2 hγ₁).ne', one_mul]
  have hE_bdd : ∃ C_E : ℝ, ∀ k, E k ≤ C_E := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hE_lim.eventually (Metric.ball_mem_nhds L_E zero_lt_one))
    let S := (Finset.range (N + 1)).image E
    have hSne : S.Nonempty :=
      ⟨E 0, Finset.mem_image_of_mem E (Finset.mem_range.2 (Nat.zero_lt_succ N))⟩
    refine ⟨max (S.max' hSne) (L_E + 1), fun k ↦ ?_⟩
    by_cases hk : k ≤ N
    · exact (Finset.le_max' S (E k) (Finset.mem_image_of_mem E (Finset.mem_range.2
        (Nat.lt_succ_of_le hk)))).trans (le_max_left _ _)
    · have hk' := hN k (by omega); rw [Real.dist_eq, abs_lt] at hk'
      linarith [le_max_right (S.max' hSne) (L_E + 1)]
  obtain ⟨C_E, hCE⟩ := hE_bdd
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have hb_div_k_lim : Tendsto (fun k : ℕ ↦ b k / (k : ℝ)) atTop (𝓝 β⁻¹) :=
    (hb_lim.inv₀ hβ_pos.ne').congr fun k ↦ by rw [inv_div]
  have hb_inv_lim : Tendsto (fun k : ℕ ↦ (b k)⁻¹) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * ((k : ℝ) / b k)) atTop (𝓝 (0 * β)) :=
      tendsto_one_div_atTop_nhds_zero_nat.mul hb_lim
    rw [zero_mul] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    field_simp [(Nat.cast_ne_zero.2 (by omega) : (k : ℝ) ≠ 0)]
  have hcf_lim : Tendsto (fun k ↦ c k * ((f (x k)).toReal - minValue f)) atTop (𝓝 0) := by
    have hup : ∀ᶠ k in atTop, 0 ≤ c k * ((f (x k)).toReal - minValue f) ∧
        c k * ((f (x k)).toReal - minValue f) ≤ γ₂ * (b k)⁻¹ * C_E := by
      filter_upwards [eventually_ge_atTop K₁] with k hk
      have hk1 := hK₁.trans hk; have hbk := hparam.b_pos_of_pos hk1
      have hAk : 0 < A k := by rw [hA k]; exact hparam.mul_ab_pos_of_pos hk1
      have hgap_le : (f (x k)).toReal - minValue f ≤ C_E / A k := by
        rw [le_div_iff₀ hAk]
        have hEk := hCE k; simp only [E, discreteLyapunov_def, hmin_eq] at hEk
        linarith [(by positivity : 0 ≤ (1 / 2 : ℝ) * normL L (z k - xStar) ^ 2)]
      have hck := (hc_bounds k ((le_max_left K 1).trans hk)).2
      have hdiv : a k / A k = (b k)⁻¹ := by
        rw [hA k]; field_simp [(hparam.a_pos_of_pos hk1).ne', hbk.ne']
      refine ⟨mul_nonneg (hparam.c_pos k).le (hgap_nn k), ?_⟩
      calc c k * ((f (x k)).toReal - minValue f)
          ≤ (γ₂ * a k) * (C_E / A k) :=
            mul_le_mul hck hgap_le (hgap_nn k) (mul_nonneg hγ₂.le (hparam.a_nonneg k))
        _ = γ₂ * (a k / A k) * C_E := by ring
        _ = γ₂ * (b k)⁻¹ * C_E := by rw [hdiv]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_const_nhds.mul hb_inv_lim).mul_const C_E)
      (hup.mono fun _ h ↦ h.1) (hup.mono fun _ h ↦ h.2)
  obtain ⟨M₀, hM₀⟩ := hc_diff_bdd
  set M : ℝ := max 0 M₀
  have hc_diff_le : ∀ k ≥ 1, c (k + 1) - c k ≤ M * a k := fun k hk ↦ by
    have hmem : (c (k + 1) - c k) / a k ∈
        Set.range fun j : {j : ℕ // 1 ≤ j} ↦ (c (j.1 + 1) - c j.1) / a j.1 := ⟨⟨k, hk⟩, rfl⟩
    exact (div_le_iff₀ (hparam.a_pos_of_pos hk)).1 ((hM₀ hmem).trans (le_max_right 0 M₀))
  obtain ⟨⟨L_Eα, hEα_lim⟩, hsum_vel⟩ :=
    sppa_sublinear_b_E_alpha hL hf hparam hA hd (le_max_left 0 M₀) hA_mono hA_le hc_diff_le
      hxStar hx₀ hK₁ (fun k hk ↦ by
        have := (hc_bounds k ((le_max_left K 1).trans hk)).1; nlinarith [hparam.a_nonneg k])
  set α : ℝ := (1 - d) / (2 * (1 + M))
  have hα_pos : 0 < α := div_pos (sub_pos.2 hd.2) (by positivity)
  set L_G : ℝ := (L_Eα - L_E) / α
  have hG_lim : Tendsto (fun k ↦ c k * ((f (x k)).toReal - (f xStar).toReal) +
      (1 / 2 : ℝ) * normL L (x k - xStar) ^ 2 - innerL L (x k - xStar) (z k - xStar))
      atTop (𝓝 L_G) := by
    refine ((hEα_lim.sub hE_lim).div_const α).congr fun k ↦ ?_
    simp only [discreteLyapunov_def]; field_simp [hα_pos.ne']; ring
  have hxz_lim : Tendsto (fun k ↦ (1 / 2 : ℝ) * normL L (x k - xStar) ^ 2 -
      innerL L (x k - xStar) (z k - xStar)) atTop (𝓝 L_G) := by
    have hsub := hG_lim.sub hcf_lim; rw [sub_zero] at hsub
    exact hsub.congr fun k ↦ by rw [hmin_eq]; ring
  set v : ℕ → H := fun k ↦ (b k + 1) • (x (k + 1) - x k) + c k • posDefInv L hL (g k)
  set Hseq : ℕ → ℝ := fun k ↦
    A k * ((f (x k)).toReal - minValue f) + (1 / 2 : ℝ) * normL L (v k) ^ 2
  have hH_tendsto : Tendsto Hseq atTop (𝓝 (L_E + L_G)) := by
    refine (hE_lim.add hxz_lim).congr fun k ↦ ?_
    have hz0 := sppaZ_eq hL f a b c x₀ (hparam.b_nonneg k) (hparam.c_pos k)
    change z k = b k • (x (k + 1) - x k) + c k • posDefInv L hL (g k) + x (k + 1) at hz0
    have hv_eq : z k - x k = v k := by dsimp only [v]; rw [hz0]; module
    have hpol := normL_sub_sq hL.isPositive (z k - xStar) (x k - xStar)
    have hsub_eq : (z k - xStar) - (x k - xStar) = v k := by rw [← hv_eq]; abel
    rw [hsub_eq, innerL_comm hL.isSymmetric (z k - xStar) (x k - xStar)] at hpol
    rw [discreteLyapunov_def, hmin_eq]
    dsimp only [Hseq]
    linarith
  have hsum_H := sppa_sublinear_b_Hseq_div_summable hL hf hparam hA hd hβ hA_le
    hb_div_k_lim hxStar hK₁ (fun k hk ↦ (hc_bounds k ((le_max_left K 1).trans hk)).2)
    hsum_inner hsum_grad hsum_vel
  have hH_zero : L_E + L_G = 0 := eq_zero_of_tendsto_of_summable_div_succ hH_tendsto hsum_H
  rw [hH_zero] at hH_tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hH_tendsto
    (fun k ↦ mul_nonneg (hAk_nn k) (hgap_nn k)) (fun k ↦ le_add_of_nonneg_right (by positivity))

end LittleORates

end Papers.arxiv_2412_09077
