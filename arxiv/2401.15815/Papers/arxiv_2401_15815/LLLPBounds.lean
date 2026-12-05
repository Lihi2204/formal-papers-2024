module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Wen Chang, Yingzi XU, "Success
   probability of the $L_0$-regularized box-constrained Babai point and column permutation
   strategies", arXiv:2401.15815 (v1), https://arxiv.org/abs/2401.15815. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15815.GeometricMeanBound
public import Papers.arxiv_2401_15815.PermutationStrategies
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Effects of LLL-P Column Permutations on the Success Probability (Section 5)

This module formalizes Section 5 (together with Appendix A.3) of Chang and Xu
(`arXiv:2401.15815v1`), establishing:
- Strict antitonicity of the pairwise product `\Phi(\gamma, \beta) = \rho(\gamma)\rho(\beta/\gamma)`
  on `(\beta/\mu_1, \sqrt{\beta})` and `(\sqrt{\beta}, \beta/\mu_2)` (Lemma 5).
- Monotonicity and strict inequality characterization of `P^{RB}(R)` under a single
  Lovász-violating adjacent column swap (Lemma 6).
- Monotonicity and exact equality characterization of `P^{RB}(R)` under full LLL-P
  column-permutation reduction, together with the operational detector bounds
  (Theorem 6).

## Main declarations

* `phiPair`, `phiPair_def`, `strictAntiOn_phiPair_left`, `strictAntiOn_phiPair_right`:
  pairwise product function `\Phi(\gamma, \beta)` and strict antitonicity (Lemma 5).
* `lll_adjSwap_successProbRB_ge`, `lll_adjSwap_successProbRB_le`,
  `lll_adjSwap_successProbRB_eq_iff`: single adjacent-swap LLL-P bounds (Lemma 6).
* `lllPermReduce_successProbRB_ge`, `lllPermReduce_successProbRB_le`,
  `lllPermReduce_successProbRB_eq_iff`, `permutedBabaiRB_lllPermReduce_successProb_ge`,
  `permutedBabaiRB_lllPermReduce_successProb_le`: full LLL-P column-permutation bounds and
  operational detector guarantees (Theorem 6).

## Source correspondence

- `main.tex` (`arXiv:2401.15815v1`):
  - Section 5 (`\eqref{eq:Phi}`, Lemma `\label{le:phimono}`, Appendix `\label{app:le:phimono}`):
    `phiPair`, `strictAntiOn_phiPair_left`, `strictAntiOn_phiPair_right`.
  - Section 5 (Lemma `\label{le:lllbound1}`, `\eqref{eq:lll-prob-ineq1}`,
    `\eqref{eq:lll-prob-ineq2}`):
    `lll_adjSwap_successProbRB_ge`, `lll_adjSwap_successProbRB_le`,
    `lll_adjSwap_successProbRB_eq_iff`.
  - Section 5 (Theorem `\label{th:lllbound2}`, `\eqref{eq:lll-gen-ineq1}`,
    `\eqref{eq:lll-gen-ineq2}`):
    `lllPermReduce_successProbRB_ge`, `lllPermReduce_successProbRB_le`,
    `lllPermReduce_successProbRB_eq_iff`, `permutedBabaiRB_lllPermReduce_successProb_ge`,
    `permutedBabaiRB_lllPermReduce_successProb_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Matrix Topology

namespace Papers.arxiv_2401_15815

/-! ### 1. Monotonicity of `\Phi(\gamma, \beta)` (Lemma 5) -/

/-- Pairwise product function `\Phi(\gamma, \beta) = \rho(\gamma) \cdot \rho(\beta / \gamma)` at
`\lambda = \lambda^*` (`\eqref{eq:Phi}`). -/
noncomputable def phiPair (M : ℕ) (p γ β : ℝ) : ℝ :=
  rhoRB M p (lambdaStar M p 1) 1 (Real.sqrt 2 * γ) *
    rhoRB M p (lambdaStar M p 1) 1 (Real.sqrt 2 * (β / γ))

/-- Definitional expansion of `phiPair`. -/
theorem phiPair_def (M : ℕ) (p γ β : ℝ) :
    phiPair M p γ β =
      rhoRB M p (lambdaStar M p 1) 1 (Real.sqrt 2 * γ) *
        rhoRB M p (lambdaStar M p 1) 1 (Real.sqrt 2 * (β / γ)) := by rfl

private lemma rhoRB_lambdaStar_one_eq_exp {M : ℕ} (hM : 1 ≤ M) {p r : ℝ} (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hr : 0 < r) :
    rhoRB M p (lambdaStar M p 1) 1 r =
      Real.exp (logRhoExp M p (Real.log (r / Real.sqrt 2))) := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hgam : 0 < r / Real.sqrt 2 := div_pos hr hs2
  have hpos := rhoRB_pos hM hp0 hpM (lambdaStar_nonneg hM hp0 hpM 1) zero_lt_one hr
  rw [rhoRB_eq_rhoRBGamma hM p _ one_ne_zero hr.ne', lambdaStar_def,
    mul_one] at hpos ⊢
  have h1 : 1 ^ 2 * Real.log ((1 - p) / (p / (2 * (M : ℝ)))) / 1 ^ 2 =
      Real.log ((1 - p) / (p / (2 * (M : ℝ)))) := by ring
  rw [h1] at hpos ⊢
  rw [logRhoExp_def, Real.exp_log hgam]
  exact (Real.exp_log hpos).symm

private lemma phiPair_eq_exp_logRhoExp {M : ℕ} (hM : 1 ≤ M) {p γ β : ℝ} (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hγ : 0 < γ) (hβ : 0 < β) :
    phiPair M p γ β =
      Real.exp (logRhoExp M p (Real.log γ) + logRhoExp M p (Real.log β - Real.log γ)) := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have h1 := rhoRB_lambdaStar_one_eq_exp hM hp0 hpM (mul_pos hs2 hγ)
  have h2 := rhoRB_lambdaStar_one_eq_exp hM hp0 hpM (mul_pos hs2 (div_pos hβ hγ))
  have hc1 : Real.sqrt 2 * γ / Real.sqrt 2 = γ := mul_div_cancel_left₀ _ hs2.ne'
  have hc2 : Real.sqrt 2 * (β / γ) / Real.sqrt 2 = β / γ := mul_div_cancel_left₀ _ hs2.ne'
  rw [phiPair_def, h1, h2, hc1, hc2, Real.log_div hβ.ne' hγ.ne', ← Real.exp_add]

private lemma strictAntiOn_phiPair_Icc_left {M : ℕ} {p β : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hβ : 0 < β) :
    StrictAntiOn (fun γ ↦ phiPair M p γ β) (Set.Icc (β / muOne M p) (Real.sqrt β)) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  have hγ₁_pos : 0 < γ₁ := lt_of_lt_of_le (div_pos hβ (muOne_pos M p)) hγ₁.1
  have hγ₂_pos : 0 < γ₂ := hγ₁_pos.trans hlt
  let g : ℝ → ℝ := fun ζ ↦ logRhoExp M p ζ + logRhoExp M p (Real.log β - ζ)
  have hanti : StrictAntiOn g (Set.Icc (Real.log γ₁) (Real.log γ₂)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (ContinuousOn.add
        (fun ζ _ ↦ (hasDerivAt_logRhoExp hM hp0 hpM ζ).continuousAt.continuousWithinAt)
        (fun ζ _ ↦ ((hasDerivAt_logRhoExp hM hp0 hpM (Real.log β - ζ)).comp ζ
          ((hasDerivAt_id ζ).const_sub (Real.log β))).continuousAt.continuousWithinAt))
      fun ζ hζ ↦ ?_
    rw [interior_Icc] at hζ
    have hd1 := hasDerivAt_logRhoExp hM hp0 hpM ζ
    have hd2 := (hasDerivAt_logRhoExp hM hp0 hpM (Real.log β - ζ)).comp ζ
      ((hasDerivAt_id ζ).const_sub (Real.log β))
    have hderiv : deriv g ζ =
        deriv (logRhoExp M p + logRhoExp M p ∘ HSub.hSub (Real.log β)) ζ := rfl
    rw [hderiv, (hd1.add hd2).deriv]
    have hζ_lt_half : ζ < (1 / 2) * Real.log β := by
      have h1 : ζ < Real.log (Real.sqrt β) := hζ.2.trans_le (Real.log_le_log hγ₂_pos hγ₂.2)
      rw [Real.log_sqrt hβ.le] at h1
      linarith
    have hζ_gt_lo : Real.log (β / muOne M p) < ζ :=
      (Real.log_le_log (div_pos hβ (muOne_pos M p)) hγ₁.1).trans_lt hζ.1
    rw [Real.log_div hβ.ne' (muOne_pos M p).ne'] at hζ_gt_lo
    have hlt_deriv := strictMonoOn_logRhoExpDeriv_Iic_log_muOne hM hp0 hpM
      (show ζ ≤ Real.log (muOne M p) by linarith)
      (show Real.log β - ζ ≤ Real.log (muOne M p) by linarith)
      (by linarith)
    linarith
  beta_reduce
  rw [phiPair_eq_exp_logRhoExp hM hp0 hpM hγ₂_pos hβ,
    phiPair_eq_exp_logRhoExp hM hp0 hpM hγ₁_pos hβ, Real.exp_lt_exp]
  exact hanti (Set.left_mem_Icc.mpr (Real.log_le_log hγ₁_pos hlt.le))
    (Set.right_mem_Icc.mpr (Real.log_le_log hγ₁_pos hlt.le))
    (Real.log_lt_log hγ₁_pos hlt)

private lemma strictAntiOn_phiPair_Icc_right {M : ℕ} {p β : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hβ : 0 < β) :
    StrictAntiOn (fun γ ↦ phiPair M p γ β) (Set.Icc (Real.sqrt β) (β / muTwo M p)) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  have hγ₁_pos : 0 < γ₁ := lt_of_lt_of_le (Real.sqrt_pos.mpr hβ) hγ₁.1
  have hγ₂_pos : 0 < γ₂ := hγ₁_pos.trans hlt
  let g : ℝ → ℝ := fun ζ ↦ logRhoExp M p ζ + logRhoExp M p (Real.log β - ζ)
  have hanti : StrictAntiOn g (Set.Icc (Real.log γ₁) (Real.log γ₂)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (ContinuousOn.add
        (fun ζ _ ↦ (hasDerivAt_logRhoExp hM hp0 hpM ζ).continuousAt.continuousWithinAt)
        (fun ζ _ ↦ ((hasDerivAt_logRhoExp hM hp0 hpM (Real.log β - ζ)).comp ζ
          ((hasDerivAt_id ζ).const_sub (Real.log β))).continuousAt.continuousWithinAt))
      fun ζ hζ ↦ ?_
    rw [interior_Icc] at hζ
    have hd1 := hasDerivAt_logRhoExp hM hp0 hpM ζ
    have hd2 := (hasDerivAt_logRhoExp hM hp0 hpM (Real.log β - ζ)).comp ζ
      ((hasDerivAt_id ζ).const_sub (Real.log β))
    have hderiv : deriv g ζ =
        deriv (logRhoExp M p + logRhoExp M p ∘ HSub.hSub (Real.log β)) ζ := rfl
    rw [hderiv, (hd1.add hd2).deriv]
    have hhalf_lt_ζ : (1 / 2) * Real.log β < ζ := by
      have h1 : Real.log (Real.sqrt β) < ζ :=
        (Real.log_le_log (Real.sqrt_pos.mpr hβ) hγ₁.1).trans_lt hζ.1
      rw [Real.log_sqrt hβ.le] at h1
      linarith
    have hζ_lt_hi : ζ < Real.log (β / muTwo M p) :=
      hζ.2.trans_le (Real.log_le_log hγ₂_pos hγ₂.2)
    rw [Real.log_div hβ.ne' (muTwo_pos M p).ne'] at hζ_lt_hi
    have hlt_deriv := strictAntiOn_logRhoExpDeriv_Ici_log_muTwo hM hp0 hpM
      (show Real.log (muTwo M p) ≤ Real.log β - ζ by linarith)
      (show Real.log (muTwo M p) ≤ ζ by linarith)
      (by linarith)
    linarith
  beta_reduce
  rw [phiPair_eq_exp_logRhoExp hM hp0 hpM hγ₂_pos hβ,
    phiPair_eq_exp_logRhoExp hM hp0 hpM hγ₁_pos hβ, Real.exp_lt_exp]
  exact hanti (Set.left_mem_Icc.mpr (Real.log_le_log hγ₁_pos hlt.le))
    (Set.right_mem_Icc.mpr (Real.log_le_log hγ₁_pos hlt.le))
    (Real.log_lt_log hγ₁_pos hlt)

/-- Lemma 5(1): for `\beta > 0`, `\Phi(\gamma, \beta)` is strictly
decreasing on `(\beta / \mu_1, \sqrt{\beta})`. -/
theorem strictAntiOn_phiPair_left {M : ℕ} {p β : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hβ : 0 < β) :
    StrictAntiOn (fun γ ↦ phiPair M p γ β) (Set.Ioo (β / muOne M p) (Real.sqrt β)) :=
  (strictAntiOn_phiPair_Icc_left hM hp0 hpM hβ).mono Set.Ioo_subset_Icc_self

/-- Lemma 5(2): for `\beta > 0`, `\Phi(\gamma, \beta)` is strictly
decreasing on `(\sqrt{\beta}, \beta / \mu_2)`. -/
theorem strictAntiOn_phiPair_right {M : ℕ} {p β : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hβ : 0 < β) :
    StrictAntiOn (fun γ ↦ phiPair M p γ β) (Set.Ioo (Real.sqrt β) (β / muTwo M p)) :=
  (strictAntiOn_phiPair_Icc_right hM hp0 hpM hβ).mono Set.Ioo_subset_Icc_self

/-! ### 2. Single Lovász-violating adjacent swap bounds (Lemma 6) -/

private lemma prod_fin_split_adj {n : ℕ} (k : Fin n) (hk : k.val + 1 < n) (f : Fin n → ℝ) :
    ∏ i : Fin n, f i =
      f k * f ⟨k.val + 1, hk⟩ *
        ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≠ k ∧ i ≠ ⟨k.val + 1, hk⟩), f i := by
  let k' : Fin n := ⟨k.val + 1, hk⟩
  have hkk' : k ≠ k' := fun h ↦ by have := congrArg Fin.val h; simp [k'] at this
  have huniv : (Finset.univ : Finset (Fin n)) =
      insert k (insert k' (Finset.univ.filter (fun i : Fin n ↦ i ≠ k ∧ i ≠ k'))) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
    by_cases hik : i = k
    · exact Or.inl hik
    · by_cases hik' : i = k'
      · exact Or.inr (Or.inl hik')
      · exact Or.inr (Or.inr ⟨hik, hik'⟩)
  conv_lhs => rw [huniv]
  rw [Finset.prod_insert (by simp [hkk']),
    Finset.prod_insert (by simp [k']), mul_assoc]

private lemma rhoRB_lambdaStar_scale {M : ℕ} {p σ a : ℝ} (hσ : 0 < σ) (ha : 0 < a) :
    rhoRB M p (lambdaStar M p σ) σ a =
      rhoRB M p (lambdaStar M p 1) 1 (Real.sqrt 2 * (a / (Real.sqrt 2 * σ))) := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have harg : Real.sqrt 2 * (a / (Real.sqrt 2 * σ)) / (Real.sqrt 2 * 1) =
      a / (Real.sqrt 2 * σ) := by
    rw [mul_one, mul_div_cancel_left₀ _ hs2.ne']
  have hq : lambdaStar M p σ / a ^ 2 =
      lambdaStar M p 1 / (Real.sqrt 2 * (a / (Real.sqrt 2 * σ))) ^ 2 := by
    have hx2 : (Real.sqrt 2 * (a / (Real.sqrt 2 * σ))) ^ 2 = a ^ 2 / σ ^ 2 := by
      rw [mul_pow, div_pow, mul_pow, hsq2]; field_simp [hσ.ne']
    rw [hx2, lambdaStar_def, lambdaStar_def, one_pow, one_mul]
    field_simp [hσ.ne', ha.ne']
  have hq1 : 2 * lambdaStar M p σ / a ^ 2 =
      2 * lambdaStar M p 1 / (Real.sqrt 2 * (a / (Real.sqrt 2 * σ))) ^ 2 := by
    rw [mul_div_assoc, hq, ← mul_div_assoc]
  have hq2 : ∀ c : ℝ, lambdaStar M p σ / (a ^ 2 * c) =
      lambdaStar M p 1 / ((Real.sqrt 2 * (a / (Real.sqrt 2 * σ))) ^ 2 * c) := fun c ↦ by
    rw [← div_div, hq, div_div]
  rw [rhoRB_def, rhoRB_def, jIndex_def, jIndex_def, harg]
  simp only [alphaKj_def, hq1, hq2]

private lemma adjSwap_pair_prod_relation {n M : ℕ} {p σ : ℝ} (hσ : 0 < σ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangularPosDiag)
    (k : Fin n) (hk : k.val + 1 < n) :
    let k' : Fin n := ⟨k.val + 1, hk⟩
    let Rhat := Matrix.qrPermFactor R (Equiv.swap k k')
    let β := R k k * R k' k' / (2 * σ ^ 2)
    (rhoRB M p (lambdaStar M p σ) σ (R k k) *
        rhoRB M p (lambdaStar M p σ) σ (R k' k') =
      phiPair M p (min (R k k / (Real.sqrt 2 * σ)) (R k' k' / (Real.sqrt 2 * σ))) β ∧
     rhoRB M p (lambdaStar M p σ) σ (Rhat k k) *
        rhoRB M p (lambdaStar M p σ) σ (Rhat k' k') =
      phiPair M p (min (Rhat k k / (Real.sqrt 2 * σ)) (Rhat k' k' / (Real.sqrt 2 * σ))) β) ∧
    (rhoRB M p (lambdaStar M p σ) σ (R k k) *
        rhoRB M p (lambdaStar M p σ) σ (R k' k') =
      phiPair M p (max (R k k / (Real.sqrt 2 * σ)) (R k' k' / (Real.sqrt 2 * σ))) β ∧
     rhoRB M p (lambdaStar M p σ) σ (Rhat k k) *
        rhoRB M p (lambdaStar M p σ) σ (Rhat k' k') =
      phiPair M p (max (Rhat k k / (Real.sqrt 2 * σ)) (Rhat k' k' / (Real.sqrt 2 * σ))) β) := by
  intro k' Rhat β
  have hden : 0 < Real.sqrt 2 * σ := by positivity
  have hmul : Rhat k k * Rhat k' k' = R k k * R k' k' :=
    Matrix.qrPermFactor_adjSwap_diag_mul hR k hk
  have hRhat := Matrix.qrPermFactor_isUpperTriangularPosDiag hR (Equiv.swap k k')
  have hpair : ∀ {a b : ℝ}, 0 < a → 0 < b → a * b = R k k * R k' k' →
      rhoRB M p (lambdaStar M p σ) σ a * rhoRB M p (lambdaStar M p σ) σ b =
        phiPair M p (min (a / (Real.sqrt 2 * σ)) (b / (Real.sqrt 2 * σ))) β ∧
      rhoRB M p (lambdaStar M p σ) σ a * rhoRB M p (lambdaStar M p σ) σ b =
        phiPair M p (max (a / (Real.sqrt 2 * σ)) (b / (Real.sqrt 2 * σ))) β := by
    intro a b ha hb hab
    have hprod_ab : (a / (Real.sqrt 2 * σ)) * (b / (Real.sqrt 2 * σ)) = β := by
      dsimp only [β]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
      calc (a / (Real.sqrt 2 * σ)) * (b / (Real.sqrt 2 * σ))
          = (a * b) / (Real.sqrt 2 ^ 2 * σ ^ 2) := by ring
        _ = R k k * R k' k' / (2 * σ ^ 2) := by rw [hab, hsq2]
    rcases le_total a b with hle | hge
    · have hmin : min (a / (Real.sqrt 2 * σ)) (b / (Real.sqrt 2 * σ)) = a / (Real.sqrt 2 * σ) :=
        min_eq_left (div_le_div_of_nonneg_right hle hden.le)
      have hmax : max (a / (Real.sqrt 2 * σ)) (b / (Real.sqrt 2 * σ)) = b / (Real.sqrt 2 * σ) :=
        max_eq_right (div_le_div_of_nonneg_right hle hden.le)
      have hb_div : β / (a / (Real.sqrt 2 * σ)) = b / (Real.sqrt 2 * σ) := by
        rw [← hprod_ab]; exact mul_div_cancel_left₀ _ (div_pos ha hden).ne'
      have ha_div : β / (b / (Real.sqrt 2 * σ)) = a / (Real.sqrt 2 * σ) := by
        rw [← hprod_ab]; exact mul_div_cancel_right₀ _ (div_pos hb hden).ne'
      refine ⟨?_, ?_⟩
      · rw [hmin, phiPair_def, hb_div, rhoRB_lambdaStar_scale hσ ha, rhoRB_lambdaStar_scale hσ hb]
      · rw [hmax, phiPair_def, ha_div, rhoRB_lambdaStar_scale hσ ha,
          rhoRB_lambdaStar_scale hσ hb, mul_comm]
    · have hmin : min (a / (Real.sqrt 2 * σ)) (b / (Real.sqrt 2 * σ)) = b / (Real.sqrt 2 * σ) :=
        min_eq_right (div_le_div_of_nonneg_right hge hden.le)
      have hmax : max (a / (Real.sqrt 2 * σ)) (b / (Real.sqrt 2 * σ)) = a / (Real.sqrt 2 * σ) :=
        max_eq_left (div_le_div_of_nonneg_right hge hden.le)
      have hb_div : β / (a / (Real.sqrt 2 * σ)) = b / (Real.sqrt 2 * σ) := by
        rw [← hprod_ab]; exact mul_div_cancel_left₀ _ (div_pos ha hden).ne'
      have ha_div : β / (b / (Real.sqrt 2 * σ)) = a / (Real.sqrt 2 * σ) := by
        rw [← hprod_ab]; exact mul_div_cancel_right₀ _ (div_pos hb hden).ne'
      refine ⟨?_, ?_⟩
      · rw [hmin, phiPair_def, ha_div, rhoRB_lambdaStar_scale hσ ha,
          rhoRB_lambdaStar_scale hσ hb, mul_comm]
      · rw [hmax, phiPair_def, hb_div, rhoRB_lambdaStar_scale hσ ha, rhoRB_lambdaStar_scale hσ hb]
  obtain ⟨hR_min, hR_max⟩ := hpair (hR.diag_pos k) (hR.diag_pos k') rfl
  obtain ⟨hRh_min, hRh_max⟩ := hpair (hRhat.diag_pos k) (hRhat.diag_pos k') hmul
  exact ⟨⟨hR_min, hRh_min⟩, ⟨hR_max, hRh_max⟩⟩

private lemma min_div_le_sqrt_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    min a b ≤ Real.sqrt (a * b) := by
  have hab : 0 ≤ a * b := (mul_pos ha hb).le
  rw [← Real.sqrt_sq (le_min ha.le hb.le)]
  refine Real.sqrt_le_sqrt ?_
  calc min a b ^ 2 = min a b * min a b := sq _
    _ ≤ a * b := mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min ha.le hb.le) ha.le

private lemma sqrt_mul_le_max_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a * b) ≤ max a b := by
  rw [← Real.sqrt_sq (le_max_of_le_left ha.le)]
  refine Real.sqrt_le_sqrt ?_
  calc a * b ≤ max a b * max a b := mul_le_mul (le_max_left _ _) (le_max_right _ _) hb.le
        (le_max_of_le_left ha.le)
    _ = max a b ^ 2 := (sq _).symm

private lemma adjSwap_successProbRB_of_offDiag_zero {n M : ℕ} {p σ : ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangularPosDiag)
    (k : Fin n) (hk : k.val + 1 < n) (hoff : R k ⟨k.val + 1, hk⟩ = 0) :
    let k' : Fin n := ⟨k.val + 1, hk⟩
    successProbRB M p (lambdaStar M p σ) σ (Matrix.qrPermFactor R (Equiv.swap k k')) =
      successProbRB M p (lambdaStar M p σ) σ R := by
  intro k'
  rw [successProbRB_def, successProbRB_def, prod_fin_split_adj k hk, prod_fin_split_adj k hk]
  have hd_k := Matrix.qrPermFactor_adjSwap_diag_of_offDiag_zero hR k hk hoff k
  have hd_k' := Matrix.qrPermFactor_adjSwap_diag_of_offDiag_zero hR k hk hoff k'
  dsimp only [k'] at hd_k hd_k'
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at hd_k hd_k'
  rw [hd_k, hd_k', mul_comm (rhoRB M p (lambdaStar M p σ) σ (R k' k'))]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  obtain ⟨hik, hik'⟩ := (Finset.mem_filter.mp hi).2
  rw [Matrix.qrPermFactor_adjSwap_diag_of_ne hR k hk hik hik']

private lemma adjSwap_scaled_diag_prods {n : ℕ} {σ : ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangularPosDiag)
    (k : Fin n) (hk : k.val + 1 < n) :
    let k' : Fin n := ⟨k.val + 1, hk⟩
    let Rhat := Matrix.qrPermFactor R (Equiv.swap k k')
    let β := R k k * R k' k' / (2 * σ ^ 2)
    (R k k / (Real.sqrt 2 * σ)) * (R k' k' / (Real.sqrt 2 * σ)) = β ∧
    (Rhat k k / (Real.sqrt 2 * σ)) * (Rhat k' k' / (Real.sqrt 2 * σ)) = β := by
  intro k' Rhat β
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  refine ⟨?_, ?_⟩
  · dsimp only [β]
    calc (R k k / (Real.sqrt 2 * σ)) * (R k' k' / (Real.sqrt 2 * σ))
        = R k k * R k' k' / (Real.sqrt 2 ^ 2 * σ ^ 2) := by ring
      _ = R k k * R k' k' / (2 * σ ^ 2) := by rw [hsq2]
  · dsimp only [β]
    calc (Rhat k k / (Real.sqrt 2 * σ)) * (Rhat k' k' / (Real.sqrt 2 * σ))
        = Rhat k k * Rhat k' k' / (Real.sqrt 2 ^ 2 * σ ^ 2) := by ring
      _ = R k k * R k' k' / (2 * σ ^ 2) := by
          rw [Matrix.qrPermFactor_adjSwap_diag_mul hR k hk, hsq2]

private lemma adjSwap_rest_prod_eq_and_pos {n M : ℕ} {p σ : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangularPosDiag)
    (k : Fin n) (hk : k.val + 1 < n) :
    let k' : Fin n := ⟨k.val + 1, hk⟩
    let Rhat := Matrix.qrPermFactor R (Equiv.swap k k')
    (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≠ k ∧ i ≠ k'),
        rhoRB M p (lambdaStar M p σ) σ (Rhat i i) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≠ k ∧ i ≠ k'),
        rhoRB M p (lambdaStar M p σ) σ (R i i)) ∧
    0 < ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≠ k ∧ i ≠ k'),
        rhoRB M p (lambdaStar M p σ) σ (R i i) := by
  intro k' Rhat
  refine ⟨?_, ?_⟩
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    obtain ⟨hik, hik'⟩ := (Finset.mem_filter.mp hi).2
    dsimp only [Rhat]
    rw [Matrix.qrPermFactor_adjSwap_diag_of_ne hR k hk hik hik']
  · exact Finset.prod_pos fun i _ ↦
      rhoRB_pos hM hp0 hpM (lambdaStar_nonneg hM hp0 hpM σ) hσ (hR.diag_pos i)

/-- Lemma 6(1) (`\label{le:lllbound1}`, `\eqref{eq:lll-prob-ineq1}`): under a Lovász violation
`\delta r_{k,k}^2 > r_{k,k+1}^2 + r_{k+1,k+1}^2` (`0 < \delta \le 1`), if
`r_{k,k} \le \sqrt{2}\sigma\mu_1`, swapping adjacent columns `k` and `k + 1` does not increase
`P^{RB}(R)`. -/
theorem lll_adjSwap_successProbRB_ge {n M : ℕ} {p σ δ : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ) (hδ1 : δ ≤ 1)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangularPosDiag)
    (k : Fin n) (hk : k.val + 1 < n)
    (hviol : R k ⟨k.val + 1, hk⟩ ^ 2 + R ⟨k.val + 1, hk⟩ ⟨k.val + 1, hk⟩ ^ 2 < δ * R k k ^ 2)
    (hub : R k k ≤ Real.sqrt 2 * σ * muOne M p) :
    let k' : Fin n := ⟨k.val + 1, hk⟩
    successProbRB M p (lambdaStar M p σ) σ (Matrix.qrPermFactor R (Equiv.swap k k')) ≤
      successProbRB M p (lambdaStar M p σ) σ R := by
  intro k'
  let Rhat := Matrix.qrPermFactor R (Equiv.swap k k')
  have hRhat := Matrix.qrPermFactor_isUpperTriangularPosDiag hR (Equiv.swap k k')
  have hden : 0 < Real.sqrt 2 * σ := by positivity
  by_cases hoff : R k k' = 0
  · exact (adjSwap_successProbRB_of_offDiag_zero hR k hk hoff).le
  · obtain ⟨⟨hR_min, hRh_min⟩, _⟩ := adjSwap_pair_prod_relation (M := M) (p := p) hσ hR k hk
    obtain ⟨hprod_R, hprod_Rh⟩ := adjSwap_scaled_diag_prods (σ := σ) hR k hk
    obtain ⟨hrest, hrest_pos⟩ := adjSwap_rest_prod_eq_and_pos hM hp0 hpM hσ hR k hk
    let β := R k k * R k' k' / (2 * σ ^ 2)
    set g₁ := min (R k k / (Real.sqrt 2 * σ)) (R k' k' / (Real.sqrt 2 * σ))
    set g₂ := min (Rhat k k / (Real.sqrt 2 * σ)) (Rhat k' k' / (Real.sqrt 2 * σ))
    have hmin_lt : g₁ < g₂ := by
      have hlt := Matrix.min_diag_adjSwap_lt hR hδ1 k hk hviol hoff
      dsimp only [g₁, g₂, Rhat, k'] at hlt ⊢
      refine lt_min ?_ ?_
      · rcases min_lt_iff.mp (lt_min_iff.mp hlt).1 with h1 | h1
        · exact lt_of_le_of_lt (min_le_left _ _) (div_lt_div_of_pos_right h1 hden)
        · exact lt_of_le_of_lt (min_le_right _ _) (div_lt_div_of_pos_right h1 hden)
      · rcases min_lt_iff.mp (lt_min_iff.mp hlt).2 with h1 | h1
        · exact lt_of_le_of_lt (min_le_left _ _) (div_lt_div_of_pos_right h1 hden)
        · exact lt_of_le_of_lt (min_le_right _ _) (div_lt_div_of_pos_right h1 hden)
    have hg₁_ge : β / muOne M p ≤ g₁ := by
      have hRk_lt_mu1 : R k k / (Real.sqrt 2 * σ) ≤ muOne M p :=
        (div_le_iff₀ hden).mpr (by simpa only [mul_comm] using hub)
      have hRk'_lt_Rk : R k' k' < R k k := by
        have h1 : R k' k' ^ 2 < R k k ^ 2 := by
          nlinarith [sq_pos_of_ne_zero hoff, sq_pos_of_pos (hR.diag_pos k)]
        nlinarith [hR.diag_pos k, hR.diag_pos k']
      have hg₁_eq : g₁ = R k' k' / (Real.sqrt 2 * σ) :=
        min_eq_right (div_le_div_of_nonneg_right hRk'_lt_Rk.le hden.le)
      rw [hg₁_eq]
      dsimp only [β, k']
      rw [← hprod_R]
      have hpos2 : 0 < R k' k' / (Real.sqrt 2 * σ) := div_pos (hR.diag_pos k') hden
      calc (R k k / (Real.sqrt 2 * σ)) * (R k' k' / (Real.sqrt 2 * σ)) / muOne M p
          = (R k' k' / (Real.sqrt 2 * σ)) * ((R k k / (Real.sqrt 2 * σ)) / muOne M p) := by ring
        _ ≤ (R k' k' / (Real.sqrt 2 * σ)) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one (muOne_pos M p)).mpr hRk_lt_mu1) hpos2.le
        _ = R k' k' / (Real.sqrt 2 * σ) := mul_one _
    have hg₂_le : g₂ ≤ Real.sqrt β := by
      dsimp only [β, k']
      rw [← hprod_Rh]
      exact min_div_le_sqrt_mul (div_pos (hRhat.diag_pos k) hden)
        (div_pos (hRhat.diag_pos k') hden)
    have hβ_pos : 0 < β := div_pos (mul_pos (hR.diag_pos k) (hR.diag_pos k')) (by positivity)
    have hphi_lt : phiPair M p g₂ β < phiPair M p g₁ β :=
      strictAntiOn_phiPair_Icc_left hM hp0 hpM hβ_pos
        ⟨hg₁_ge, hmin_lt.le.trans hg₂_le⟩ ⟨hg₁_ge.trans hmin_lt.le, hg₂_le⟩ hmin_lt
    rw [successProbRB_def, successProbRB_def, prod_fin_split_adj k hk, prod_fin_split_adj k hk]
    dsimp only [Rhat, k'] at hR_min hRh_min ⊢
    rw [hrest, hR_min, hRh_min]
    exact (mul_lt_mul_of_pos_right hphi_lt hrest_pos).le

/-- Lemma 6(2) (`\label{le:lllbound1}`, `\eqref{eq:lll-prob-ineq2}`): under a Lovász violation
`\delta r_{k,k}^2 > r_{k,k+1}^2 + r_{k+1,k+1}^2` (`0 < \delta \le 1`), if
`r_{k+1,k+1} \ge \sqrt{2}\sigma\mu_2`, swapping adjacent columns `k` and `k + 1` does not decrease
`P^{RB}(R)`. -/
theorem lll_adjSwap_successProbRB_le {n M : ℕ} {p σ δ : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ) (hδ1 : δ ≤ 1)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangularPosDiag)
    (k : Fin n) (hk : k.val + 1 < n)
    (hviol : R k ⟨k.val + 1, hk⟩ ^ 2 + R ⟨k.val + 1, hk⟩ ⟨k.val + 1, hk⟩ ^ 2 < δ * R k k ^ 2)
    (hlb : Real.sqrt 2 * σ * muTwo M p ≤ R ⟨k.val + 1, hk⟩ ⟨k.val + 1, hk⟩) :
    let k' : Fin n := ⟨k.val + 1, hk⟩
    successProbRB M p (lambdaStar M p σ) σ R ≤
      successProbRB M p (lambdaStar M p σ) σ (Matrix.qrPermFactor R (Equiv.swap k k')) := by
  intro k'
  let Rhat := Matrix.qrPermFactor R (Equiv.swap k k')
  have hRhat := Matrix.qrPermFactor_isUpperTriangularPosDiag hR (Equiv.swap k k')
  have hden : 0 < Real.sqrt 2 * σ := by positivity
  by_cases hoff : R k k' = 0
  · exact (adjSwap_successProbRB_of_offDiag_zero hR k hk hoff).ge
  · obtain ⟨_, ⟨hR_max, hRh_max⟩⟩ := adjSwap_pair_prod_relation (M := M) (p := p) hσ hR k hk
    obtain ⟨hprod_R, hprod_Rh⟩ := adjSwap_scaled_diag_prods (σ := σ) hR k hk
    obtain ⟨hrest, hrest_pos⟩ := adjSwap_rest_prod_eq_and_pos hM hp0 hpM hσ hR k hk
    let β := R k k * R k' k' / (2 * σ ^ 2)
    set g₁ := max (R k k / (Real.sqrt 2 * σ)) (R k' k' / (Real.sqrt 2 * σ))
    set g₂ := max (Rhat k k / (Real.sqrt 2 * σ)) (Rhat k' k' / (Real.sqrt 2 * σ))
    have hmax_lt : g₂ < g₁ := by
      have hlt := Matrix.max_diag_adjSwap_lt hR hδ1 k hk hviol hoff
      dsimp only [g₁, g₂, Rhat, k'] at hlt ⊢
      refine max_lt ?_ ?_
      · rcases lt_max_iff.mp (max_lt_iff.mp hlt).1 with h1 | h1
        · exact lt_max_of_lt_left (div_lt_div_of_pos_right h1 hden)
        · exact lt_max_of_lt_right (div_lt_div_of_pos_right h1 hden)
      · rcases lt_max_iff.mp (max_lt_iff.mp hlt).2 with h1 | h1
        · exact lt_max_of_lt_left (div_lt_div_of_pos_right h1 hden)
        · exact lt_max_of_lt_right (div_lt_div_of_pos_right h1 hden)
    have hg₁_le : g₁ ≤ β / muTwo M p := by
      have hmu2_le_Rk' : muTwo M p ≤ R k' k' / (Real.sqrt 2 * σ) :=
        (le_div_iff₀ hden).mpr (by simpa only [mul_comm] using hlb)
      have hRk'_lt_Rk : R k' k' < R k k := by
        have h1 : R k' k' ^ 2 < R k k ^ 2 := by
          nlinarith [sq_pos_of_ne_zero hoff, sq_pos_of_pos (hR.diag_pos k)]
        nlinarith [hR.diag_pos k, hR.diag_pos k']
      have hg₁_eq : g₁ = R k k / (Real.sqrt 2 * σ) :=
        max_eq_left (div_le_div_of_nonneg_right hRk'_lt_Rk.le hden.le)
      rw [hg₁_eq]
      dsimp only [β, k']
      rw [← hprod_R]
      have hpos1 : 0 < R k k / (Real.sqrt 2 * σ) := div_pos (hR.diag_pos k) hden
      calc R k k / (Real.sqrt 2 * σ)
          = (R k k / (Real.sqrt 2 * σ)) * 1 := (mul_one _).symm
        _ ≤ (R k k / (Real.sqrt 2 * σ)) * ((R k' k' / (Real.sqrt 2 * σ)) / muTwo M p) :=
            mul_le_mul_of_nonneg_left ((one_le_div (muTwo_pos M p)).mpr hmu2_le_Rk') hpos1.le
        _ = (R k k / (Real.sqrt 2 * σ)) * (R k' k' / (Real.sqrt 2 * σ)) / muTwo M p := by ring
    have hg₂_ge : Real.sqrt β ≤ g₂ := by
      dsimp only [β, k']
      rw [← hprod_Rh]
      exact sqrt_mul_le_max_div (div_pos (hRhat.diag_pos k) hden)
        (div_pos (hRhat.diag_pos k') hden)
    have hβ_pos : 0 < β := div_pos (mul_pos (hR.diag_pos k) (hR.diag_pos k')) (by positivity)
    have hphi_lt : phiPair M p g₁ β < phiPair M p g₂ β :=
      strictAntiOn_phiPair_Icc_right hM hp0 hpM hβ_pos
        ⟨hg₂_ge, hmax_lt.le.trans hg₁_le⟩ ⟨hg₂_ge.trans hmax_lt.le, hg₁_le⟩ hmax_lt
    rw [successProbRB_def, successProbRB_def, prod_fin_split_adj k hk, prod_fin_split_adj k hk]
    dsimp only [Rhat, k'] at hR_max hRh_max ⊢
    rw [hrest, hR_max, hRh_max]
    exact (mul_lt_mul_of_pos_right hphi_lt hrest_pos).le

/-- Equality characterization in Lemma 6: under a Lovász violation and
either `r_{k,k} \le \sqrt{2}\sigma\mu_1` or `r_{k+1,k+1} \ge \sqrt{2}\sigma\mu_2`, swapping
adjacent columns `k` and `k + 1` leaves `P^{RB}(R)` unchanged if and only if `r_{k, k+1} = 0`. -/
theorem lll_adjSwap_successProbRB_eq_iff {n M : ℕ} {p σ δ : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ) (hδ1 : δ ≤ 1)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangularPosDiag)
    (k : Fin n) (hk : k.val + 1 < n)
    (hviol : R k ⟨k.val + 1, hk⟩ ^ 2 + R ⟨k.val + 1, hk⟩ ⟨k.val + 1, hk⟩ ^ 2 < δ * R k k ^ 2)
    (hbound : R k k ≤ Real.sqrt 2 * σ * muOne M p ∨
      Real.sqrt 2 * σ * muTwo M p ≤ R ⟨k.val + 1, hk⟩ ⟨k.val + 1, hk⟩) :
    let k' : Fin n := ⟨k.val + 1, hk⟩
    successProbRB M p (lambdaStar M p σ) σ (Matrix.qrPermFactor R (Equiv.swap k k')) =
      successProbRB M p (lambdaStar M p σ) σ R ↔
    R k k' = 0 := by
  intro k'
  refine ⟨fun heq ↦ ?_, fun hoff ↦ ?_⟩
  · by_contra hoff
    let Rhat := Matrix.qrPermFactor R (Equiv.swap k k')
    have hRhat := Matrix.qrPermFactor_isUpperTriangularPosDiag hR (Equiv.swap k k')
    have hden : 0 < Real.sqrt 2 * σ := by positivity
    let β := R k k * R k' k' / (2 * σ ^ 2)
    have hβ_pos : 0 < β := div_pos (mul_pos (hR.diag_pos k) (hR.diag_pos k')) (by positivity)
    obtain ⟨hprod_R, hprod_Rh⟩ := adjSwap_scaled_diag_prods (σ := σ) hR k hk
    obtain ⟨hrest, hrest_pos⟩ := adjSwap_rest_prod_eq_and_pos hM hp0 hpM hσ hR k hk
    have hRk'_lt_Rk : R k' k' < R k k := by
      have h1 : R k' k' ^ 2 < R k k ^ 2 := by
        nlinarith [sq_pos_of_ne_zero hoff, sq_pos_of_pos (hR.diag_pos k)]
      nlinarith [hR.diag_pos k, hR.diag_pos k']
    rcases hbound with hub | hlb
    · obtain ⟨⟨hR_min, hRh_min⟩, _⟩ := adjSwap_pair_prod_relation (M := M) (p := p) hσ hR k hk
      set g₁ := min (R k k / (Real.sqrt 2 * σ)) (R k' k' / (Real.sqrt 2 * σ))
      set g₂ := min (Rhat k k / (Real.sqrt 2 * σ)) (Rhat k' k' / (Real.sqrt 2 * σ))
      have hmin_lt : g₁ < g₂ := by
        have hlt := Matrix.min_diag_adjSwap_lt hR hδ1 k hk hviol hoff
        dsimp only [g₁, g₂, Rhat, k'] at hlt ⊢
        rcases min_lt_iff.mp hlt with h1 | h1
        · refine lt_min ?_ ?_
          · exact lt_of_le_of_lt (min_le_left _ _)
              (div_lt_div_of_pos_right (lt_min_iff.mp h1).1 hden)
          · exact lt_of_le_of_lt (min_le_left _ _)
              (div_lt_div_of_pos_right (lt_min_iff.mp h1).2 hden)
        · refine lt_min ?_ ?_
          · exact lt_of_le_of_lt (min_le_right _ _)
              (div_lt_div_of_pos_right (lt_min_iff.mp h1).1 hden)
          · exact lt_of_le_of_lt (min_le_right _ _)
              (div_lt_div_of_pos_right (lt_min_iff.mp h1).2 hden)
      have hg₁_ge : β / muOne M p ≤ g₁ := by
        have hRk_lt_mu1 : R k k / (Real.sqrt 2 * σ) ≤ muOne M p :=
          (div_le_iff₀ hden).mpr (by simpa only [mul_comm] using hub)
        have hg₁_eq : g₁ = R k' k' / (Real.sqrt 2 * σ) :=
          min_eq_right (div_le_div_of_nonneg_right hRk'_lt_Rk.le hden.le)
        rw [hg₁_eq]
        dsimp only [β, k']
        rw [← hprod_R]
        have hpos2 : 0 < R k' k' / (Real.sqrt 2 * σ) := div_pos (hR.diag_pos k') hden
        calc (R k k / (Real.sqrt 2 * σ)) * (R k' k' / (Real.sqrt 2 * σ)) / muOne M p
            = (R k' k' / (Real.sqrt 2 * σ)) * ((R k k / (Real.sqrt 2 * σ)) / muOne M p) := by ring
          _ ≤ (R k' k' / (Real.sqrt 2 * σ)) * 1 :=
              mul_le_mul_of_nonneg_left ((div_le_one (muOne_pos M p)).mpr hRk_lt_mu1) hpos2.le
          _ = R k' k' / (Real.sqrt 2 * σ) := mul_one _
      have hg₂_le : g₂ ≤ Real.sqrt β := by
        dsimp only [β, k']
        rw [← hprod_Rh]
        exact min_div_le_sqrt_mul (div_pos (hRhat.diag_pos k) hden)
          (div_pos (hRhat.diag_pos k') hden)
      have hphi_lt : phiPair M p g₂ β < phiPair M p g₁ β :=
        strictAntiOn_phiPair_Icc_left hM hp0 hpM hβ_pos
          ⟨hg₁_ge, hmin_lt.le.trans hg₂_le⟩ ⟨hg₁_ge.trans hmin_lt.le, hg₂_le⟩ hmin_lt
      have hlt_sp : successProbRB M p (lambdaStar M p σ) σ Rhat <
          successProbRB M p (lambdaStar M p σ) σ R := by
        rw [successProbRB_def, successProbRB_def, prod_fin_split_adj k hk, prod_fin_split_adj k hk]
        dsimp only [Rhat, k'] at hR_min hRh_min ⊢
        rw [hrest, hR_min, hRh_min]
        exact mul_lt_mul_of_pos_right hphi_lt hrest_pos
      exact hlt_sp.ne heq
    · obtain ⟨_, ⟨hR_max, hRh_max⟩⟩ := adjSwap_pair_prod_relation (M := M) (p := p) hσ hR k hk
      set g₁ := max (R k k / (Real.sqrt 2 * σ)) (R k' k' / (Real.sqrt 2 * σ))
      set g₂ := max (Rhat k k / (Real.sqrt 2 * σ)) (Rhat k' k' / (Real.sqrt 2 * σ))
      have hmax_lt : g₂ < g₁ := by
        have hlt := Matrix.max_diag_adjSwap_lt hR hδ1 k hk hviol hoff
        dsimp only [g₁, g₂, Rhat, k'] at hlt ⊢
        refine max_lt ?_ ?_
        · rcases lt_max_iff.mp (max_lt_iff.mp hlt).1 with h1 | h1
          · exact lt_max_of_lt_left (div_lt_div_of_pos_right h1 hden)
          · exact lt_max_of_lt_right (div_lt_div_of_pos_right h1 hden)
        · rcases lt_max_iff.mp (max_lt_iff.mp hlt).2 with h1 | h1
          · exact lt_max_of_lt_left (div_lt_div_of_pos_right h1 hden)
          · exact lt_max_of_lt_right (div_lt_div_of_pos_right h1 hden)
      have hg₁_le : g₁ ≤ β / muTwo M p := by
        have hmu2_le_Rk' : muTwo M p ≤ R k' k' / (Real.sqrt 2 * σ) :=
          (le_div_iff₀ hden).mpr (by simpa only [mul_comm] using hlb)
        have hg₁_eq : g₁ = R k k / (Real.sqrt 2 * σ) :=
          max_eq_left (div_le_div_of_nonneg_right hRk'_lt_Rk.le hden.le)
        rw [hg₁_eq]
        dsimp only [β, k']
        rw [← hprod_R]
        have hpos1 : 0 < R k k / (Real.sqrt 2 * σ) := div_pos (hR.diag_pos k) hden
        calc R k k / (Real.sqrt 2 * σ)
            = (R k k / (Real.sqrt 2 * σ)) * 1 := (mul_one _).symm
          _ ≤ (R k k / (Real.sqrt 2 * σ)) * ((R k' k' / (Real.sqrt 2 * σ)) / muTwo M p) :=
              mul_le_mul_of_nonneg_left ((one_le_div (muTwo_pos M p)).mpr hmu2_le_Rk') hpos1.le
          _ = (R k k / (Real.sqrt 2 * σ)) * (R k' k' / (Real.sqrt 2 * σ)) / muTwo M p := by ring
      have hg₂_ge : Real.sqrt β ≤ g₂ := by
        dsimp only [β, k']
        rw [← hprod_Rh]
        exact sqrt_mul_le_max_div (div_pos (hRhat.diag_pos k) hden)
          (div_pos (hRhat.diag_pos k') hden)
      have hphi_lt : phiPair M p g₁ β < phiPair M p g₂ β :=
        strictAntiOn_phiPair_Icc_right hM hp0 hpM hβ_pos
          ⟨hg₂_ge, hmax_lt.le.trans hg₁_le⟩ ⟨hg₂_ge.trans hmax_lt.le, hg₁_le⟩ hmax_lt
      have hlt_sp : successProbRB M p (lambdaStar M p σ) σ R <
          successProbRB M p (lambdaStar M p σ) σ Rhat := by
        rw [successProbRB_def, successProbRB_def, prod_fin_split_adj k hk, prod_fin_split_adj k hk]
        dsimp only [Rhat, k'] at hR_max hRh_max ⊢
        rw [hrest, hR_max, hRh_max]
        exact mul_lt_mul_of_pos_right hphi_lt hrest_pos
      exact hlt_sp.ne' heq
  · exact adjSwap_successProbRB_of_offDiag_zero hR k hk hoff

/-! ### 3. Full LLL-P column-permutation bounds (Theorem 6) -/

private lemma prodAdjSwaps_append_singleton {n : ℕ} (ks : List (Fin n)) (k : Fin n) :
    Matrix.prodAdjSwaps (ks ++ [k]) = Matrix.prodAdjSwaps ks * Matrix.adjSwapOfFin k := by
  induction ks with
  | nil => simp
  | cons x xs ih => simp [ih, mul_assoc]

private lemma qrPermFactor_prodAdjSwaps_take_succ {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangularPosDiag) {ks : List (Fin n)} {m : ℕ} (hm : m < ks.length)
    (hk : ks[m].val + 1 < n) :
    Matrix.qrPermFactor R (Matrix.prodAdjSwaps (ks.take (m + 1))) =
      Matrix.qrPermFactor
        (Matrix.qrPermFactor R (Matrix.prodAdjSwaps (ks.take m)))
        (Equiv.swap ks[m] ⟨ks[m].val + 1, hk⟩) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hm, Option.toList_some,
    prodAdjSwaps_append_singleton, ← Matrix.qrPermFactor_mul hR]
  congr 1
  simp [hk]

private lemma adjSwap_diag_preserve_bounds {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} {δ lo hi : ℝ}
    (hR : R.IsUpperTriangularPosDiag) (hδ1 : δ ≤ 1) (k : Fin n) (hk : k.val + 1 < n)
    (hviol : R k ⟨k.val + 1, hk⟩ ^ 2 + R ⟨k.val + 1, hk⟩ ⟨k.val + 1, hk⟩ ^ 2 < δ * R k k ^ 2)
    (hlo : ∀ i : Fin n, lo ≤ R i i) (hhi : ∀ i : Fin n, R i i ≤ hi) :
    (∀ i : Fin n, lo ≤ Matrix.qrPermFactor R (Equiv.swap k ⟨k.val + 1, hk⟩) i i) ∧
    (∀ i : Fin n, Matrix.qrPermFactor R (Equiv.swap k ⟨k.val + 1, hk⟩) i i ≤ hi) := by
  let k' : Fin n := ⟨k.val + 1, hk⟩
  have hmin := Matrix.min_diag_adjSwap_le hR hδ1 k hk hviol
  have hmax := Matrix.max_diag_adjSwap_le hR hδ1 k hk hviol
  dsimp only at hmin hmax
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · by_cases hik : i = k
    · rw [hik]; exact le_trans (le_min (hlo k) (hlo k')) (le_min_iff.mp hmin).1
    · by_cases hik' : i = k'
      · rw [hik']; exact le_trans (le_min (hlo k) (hlo k')) (le_min_iff.mp hmin).2
      · rw [Matrix.qrPermFactor_adjSwap_diag_of_ne hR k hk hik hik']; exact hlo i
  · by_cases hik : i = k
    · rw [hik]; exact le_trans (max_le_iff.mp hmax).1 (max_le (hhi k) (hhi k'))
    · by_cases hik' : i = k'
      · rw [hik']; exact le_trans (max_le_iff.mp hmax).2 (max_le (hhi k) (hhi k'))
      · rw [Matrix.qrPermFactor_adjSwap_diag_of_ne hR k hk hik hik']; exact hhi i

private lemma lllPermTrace_prefix_bounds_and_mono {n M : ℕ} {p σ δ : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangularPosDiag) :
    let T := Matrix.lllPermTrace R δ hR hδ0 hδ1
    ((∀ i : Fin n, R i i ≤ Real.sqrt 2 * σ * muOne M p) → ∀ (m : ℕ), m ≤ T.length →
      (∀ i : Fin n, Matrix.qrPermFactor R (Matrix.prodAdjSwaps (T.take m)) i i ≤
        Real.sqrt 2 * σ * muOne M p) ∧
      successProbRB M p (lambdaStar M p σ) σ
        (Matrix.qrPermFactor R (Matrix.prodAdjSwaps (T.take m))) ≤
      successProbRB M p (lambdaStar M p σ) σ R) ∧
    ((∀ i : Fin n, Real.sqrt 2 * σ * muTwo M p ≤ R i i) → ∀ (m : ℕ), m ≤ T.length →
      (∀ i : Fin n, Real.sqrt 2 * σ * muTwo M p ≤
        Matrix.qrPermFactor R (Matrix.prodAdjSwaps (T.take m)) i i) ∧
      successProbRB M p (lambdaStar M p σ) σ R ≤
      successProbRB M p (lambdaStar M p σ) σ
        (Matrix.qrPermFactor R (Matrix.prodAdjSwaps (T.take m)))) := by
  intro T
  obtain ⟨_, hstep, _, _⟩ := Matrix.lllPermTrace_spec R δ hR hδ0 hδ1
  refine ⟨?_, ?_⟩
  · intro hub m hm
    induction m with
    | zero =>
      simp only [List.take_zero, Matrix.prodAdjSwaps_nil, Matrix.qrPermFactor_one hR]
      exact ⟨hub, le_rfl⟩
    | succ m' ih =>
      have hm' : m' < T.length := Nat.lt_of_succ_le hm
      obtain ⟨ih_ub, ih_sp⟩ := ih hm'.le
      obtain ⟨hk, hviol⟩ := hstep m' hm'
      let Rm := Matrix.qrPermFactor R (Matrix.prodAdjSwaps (T.take m'))
      have hRm : Rm.IsUpperTriangularPosDiag :=
        Matrix.qrPermFactor_isUpperTriangularPosDiag hR _
      rw [qrPermFactor_prodAdjSwaps_take_succ hR hm' hk]
      refine ⟨(adjSwap_diag_preserve_bounds hRm hδ1 T[m'] hk hviol
        (fun i ↦ (hRm.diag_pos i).le) ih_ub).2, ?_⟩
      exact (lll_adjSwap_successProbRB_ge hM hp0 hpM hσ hδ1 hRm T[m'] hk hviol
        (ih_ub T[m'])).trans ih_sp
  · intro hlb m hm
    induction m with
    | zero =>
      simp only [List.take_zero, Matrix.prodAdjSwaps_nil, Matrix.qrPermFactor_one hR]
      exact ⟨hlb, le_rfl⟩
    | succ m' ih =>
      have hm' : m' < T.length := Nat.lt_of_succ_le hm
      obtain ⟨ih_lb, ih_sp⟩ := ih hm'.le
      obtain ⟨hk, hviol⟩ := hstep m' hm'
      let Rm := Matrix.qrPermFactor R (Matrix.prodAdjSwaps (T.take m'))
      have hRm : Rm.IsUpperTriangularPosDiag :=
        Matrix.qrPermFactor_isUpperTriangularPosDiag hR _
      rw [qrPermFactor_prodAdjSwaps_take_succ hR hm' hk]
      refine ⟨(adjSwap_diag_preserve_bounds hRm hδ1 T[m'] hk hviol
        ih_lb (fun i ↦ Finset.single_le_sum (fun j _ ↦ (hRm.diag_pos j).le)
          (Finset.mem_univ i))).1, ?_⟩
      exact ih_sp.trans (lll_adjSwap_successProbRB_le hM hp0 hpM hσ hδ1 hRm T[m'] hk hviol
        (ih_lb ⟨T[m'].val + 1, hk⟩))

/-- Theorem 6(1) (`\label{th:lllbound2}`, `\eqref{eq:lll-gen-ineq1}`): if
`\max_k r_{kk} \le \sqrt{2}\sigma\mu_1`, then LLL-P reduction (`0 < \delta \le 1`) does not
increase `P^{RB}(R)`. -/
theorem lllPermReduce_successProbRB_ge {n M : ℕ} {p σ δ : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangularPosDiag)
    (hub : ∀ k : Fin n, R k k ≤ Real.sqrt 2 * σ * muOne M p) :
    successProbRB M p (lambdaStar M p σ) σ
        (Matrix.qrPermFactor R (Matrix.lllPermReduce R δ hR hδ0 hδ1)) ≤
      successProbRB M p (lambdaStar M p σ) σ R := by
  obtain ⟨hperm, _, _, _⟩ := Matrix.lllPermTrace_spec R δ hR hδ0 hδ1
  have h := ((lllPermTrace_prefix_bounds_and_mono hM hp0 hpM hσ hδ0 hδ1 hR).1 hub
    (Matrix.lllPermTrace R δ hR hδ0 hδ1).length le_rfl).2
  rwa [List.take_length, ← hperm] at h

/-- Theorem 6(2) (`\label{th:lllbound2}`, `\eqref{eq:lll-gen-ineq2}`): if
`\min_k r_{kk} \ge \sqrt{2}\sigma\mu_2`, then LLL-P reduction (`0 < \delta \le 1`) does not
decrease `P^{RB}(R)`. -/
theorem lllPermReduce_successProbRB_le {n M : ℕ} {p σ δ : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangularPosDiag)
    (hlb : ∀ k : Fin n, Real.sqrt 2 * σ * muTwo M p ≤ R k k) :
    successProbRB M p (lambdaStar M p σ) σ R ≤
      successProbRB M p (lambdaStar M p σ) σ
        (Matrix.qrPermFactor R (Matrix.lllPermReduce R δ hR hδ0 hδ1)) := by
  obtain ⟨hperm, _, _, _⟩ := Matrix.lllPermTrace_spec R δ hR hδ0 hδ1
  have h := ((lllPermTrace_prefix_bounds_and_mono hM hp0 hpM hσ hδ0 hδ1 hR).2 hlb
    (Matrix.lllPermTrace R δ hR hδ0 hδ1).length le_rfl).2
  rwa [List.take_length, ← hperm] at h

/-- Equality characterization in Theorem 6: under either diagonal bound
`\max_k r_{kk} \le \sqrt{2}\sigma\mu_1` or `\min_k r_{kk} \ge \sqrt{2}\sigma\mu_2`, LLL-P
reduction preserves `P^{RB}(R)` if and only if at every swap step `m` in
`Matrix.lllPermTrace R δ`, the swapped superdiagonal entry vanishes (in particular whenever no
swaps occur). -/
theorem lllPermReduce_successProbRB_eq_iff {n M : ℕ} {p σ δ : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangularPosDiag)
    (hbound : (∀ k : Fin n, R k k ≤ Real.sqrt 2 * σ * muOne M p) ∨
      (∀ k : Fin n, Real.sqrt 2 * σ * muTwo M p ≤ R k k)) :
    let T := Matrix.lllPermTrace R δ hR hδ0 hδ1
    successProbRB M p (lambdaStar M p σ) σ
        (Matrix.qrPermFactor R (Matrix.lllPermReduce R δ hR hδ0 hδ1)) =
      successProbRB M p (lambdaStar M p σ) σ R ↔
    ∀ (m : ℕ) (hm : m < T.length),
      ∃ hk : T[m].val + 1 < n,
        Matrix.qrPermFactor R (Matrix.prodAdjSwaps (T.take m))
          T[m] ⟨T[m].val + 1, hk⟩ = 0 := by
  intro T
  obtain ⟨hperm, hstep, _, _⟩ := Matrix.lllPermTrace_spec R δ hR hδ0 hδ1
  have hprefix := lllPermTrace_prefix_bounds_and_mono hM hp0 hpM hσ hδ0 hδ1 hR
  suffices h : ∀ (L : ℕ) (hL : L ≤ T.length),
      (successProbRB M p (lambdaStar M p σ) σ
          (Matrix.qrPermFactor R (Matrix.prodAdjSwaps (T.take L))) =
        successProbRB M p (lambdaStar M p σ) σ R ↔
      ∀ (m : ℕ) (hm : m < L),
        ∃ hk : T[m].val + 1 < n,
          Matrix.qrPermFactor R (Matrix.prodAdjSwaps (T.take m))
            T[m] ⟨T[m].val + 1, hk⟩ = 0) by
    have hfull := h T.length le_rfl
    rwa [List.take_length, ← hperm] at hfull
  intro L hL; induction L with
  | zero =>
    simp [Matrix.qrPermFactor_one hR]
  | succ L' ih =>
    have hL'_lt : L' < T.length := Nat.lt_of_succ_le hL
    obtain ⟨hk, hviol⟩ := hstep L' hL'_lt
    let Rm := Matrix.qrPermFactor R (Matrix.prodAdjSwaps (T.take L'))
    have hRm : Rm.IsUpperTriangularPosDiag := Matrix.qrPermFactor_isUpperTriangularPosDiag hR _
    rw [qrPermFactor_prodAdjSwaps_take_succ hR hL'_lt hk]
    have hbound_Rm : Rm T[L'] T[L'] ≤ Real.sqrt 2 * σ * muOne M p ∨
        Real.sqrt 2 * σ * muTwo M p ≤ Rm ⟨T[L'].val + 1, hk⟩ ⟨T[L'].val + 1, hk⟩ := by
      rcases hbound with hub | hlb
      · exact Or.inl ((hprefix.1 hub L' hL'_lt.le).1 T[L'])
      · exact Or.inr ((hprefix.2 hlb L' hL'_lt.le).1 ⟨T[L'].val + 1, hk⟩)
    have hstep_eq := lll_adjSwap_successProbRB_eq_iff hM hp0 hpM hσ hδ1 hRm T[L'] hk hviol
      hbound_Rm
    dsimp only at hstep_eq
    refine ⟨fun heq ↦ ?_, fun hall ↦ ?_⟩
    · have hcur_eq : successProbRB M p (lambdaStar M p σ) σ Rm =
          successProbRB M p (lambdaStar M p σ) σ R := by
        rcases hbound with hub | hlb
        · exact le_antisymm (hprefix.1 hub L' hL'_lt.le).2
            (heq ▸ lll_adjSwap_successProbRB_ge hM hp0 hpM hσ hδ1 hRm T[L'] hk hviol
              ((hprefix.1 hub L' hL'_lt.le).1 T[L']))
        · exact le_antisymm
            ((lll_adjSwap_successProbRB_le hM hp0 hpM hσ hδ1 hRm T[L'] hk hviol
              ((hprefix.2 hlb L' hL'_lt.le).1 ⟨T[L'].val + 1, hk⟩)).trans heq.le)
            (hprefix.2 hlb L' hL'_lt.le).2
      have hlast_eq : successProbRB M p (lambdaStar M p σ) σ
          (Matrix.qrPermFactor Rm (Equiv.swap T[L'] ⟨T[L'].val + 1, hk⟩)) =
          successProbRB M p (lambdaStar M p σ) σ Rm := heq.trans hcur_eq.symm
      intro m hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm' | rfl
      · exact (ih hL'_lt.le).mp hcur_eq m hm'
      · exact ⟨hk, hstep_eq.mp hlast_eq⟩
    · have hprev := (ih hL'_lt.le).mpr fun m hm' ↦ hall m (Nat.lt_succ_of_lt hm')
      obtain ⟨hk', hoff⟩ := hall L' (Nat.lt_succ_self L')
      have hsame : (⟨T[L'].val + 1, hk⟩ : Fin n) = ⟨T[L'].val + 1, hk'⟩ := rfl
      rw [← hsame] at hoff
      exact (hstep_eq.mpr hoff).trans hprev

/-- Operational Theorem 6(1): if `\max_k r_{kk} \le \sqrt{2}\sigma\mu_1`, the column-permuted
Babai detector under LLL-P reduction has success probability at most that of the unpermuted Babai
detector. -/
theorem permutedBabaiRB_lllPermReduce_successProb_ge {n M : ℕ} {p σ δ : ℝ} (hM : 1 ≤ M)
    (hp0 : 0 < p) (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangularPosDiag)
    (hub : ∀ k : Fin n, R k k ≤ Real.sqrt 2 * σ * muOne M p) :
    (babaiJointLaw n M p hM hp0 hpM σ).real
        {ω | permutedBabaiRB M R (Matrix.lllPermReduce R δ hR hδ0 hδ1)
          (babaiObs R ω) (lambdaStar M p σ) = ω.1} ≤
      (babaiJointLaw n M p hM hp0 hpM σ).real
        {ω | babaiRB M R (babaiObs R ω) (lambdaStar M p σ) = ω.1} := by
  have hlam := lambdaStar_nonneg hM hp0 hpM σ
  rw [permutedBabaiRB_successProb_eq hM hp0 hpM hσ hlam hR,
    babaiRB_successProb_eq hM hp0 hpM hσ hlam hR.isUpperTriangular hR.diag_pos]
  exact lllPermReduce_successProbRB_ge hM hp0 hpM hσ hδ0 hδ1 hR hub

/-- Operational Theorem 6(2): if `\min_k r_{kk} \ge \sqrt{2}\sigma\mu_2`, the column-permuted
Babai detector under LLL-P reduction has success probability at least that of the unpermuted Babai
detector. -/
theorem permutedBabaiRB_lllPermReduce_successProb_le {n M : ℕ} {p σ δ : ℝ} (hM : 1 ≤ M)
    (hp0 : 0 < p) (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangularPosDiag)
    (hlb : ∀ k : Fin n, Real.sqrt 2 * σ * muTwo M p ≤ R k k) :
    (babaiJointLaw n M p hM hp0 hpM σ).real
        {ω | babaiRB M R (babaiObs R ω) (lambdaStar M p σ) = ω.1} ≤
      (babaiJointLaw n M p hM hp0 hpM σ).real
        {ω | permutedBabaiRB M R (Matrix.lllPermReduce R δ hR hδ0 hδ1)
          (babaiObs R ω) (lambdaStar M p σ) = ω.1} := by
  have hlam := lambdaStar_nonneg hM hp0 hpM σ
  rw [permutedBabaiRB_successProb_eq hM hp0 hpM hσ hlam hR,
    babaiRB_successProb_eq hM hp0 hpM hσ hlam hR.isUpperTriangular hR.diag_pos]
  exact lllPermReduce_successProbRB_le hM hp0 hpM hσ hδ0 hδ1 hR hlb

end Papers.arxiv_2401_15815
