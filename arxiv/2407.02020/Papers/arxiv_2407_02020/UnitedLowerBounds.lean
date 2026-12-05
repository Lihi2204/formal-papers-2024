module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demyan Yarmoshik, Alexander Rogozin,
   Nikita Kiselev, Daniil Dorin, Alexander Gasnikov, Dmitry Kovalev,
   "Decentralized Optimization with Coupled Constraints", arXiv:2407.02020,
   https://arxiv.org/abs/2407.02020. Original paper copyright (c) 2024-2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_02020.UnitedOracleModel

/-!
# Theorem 2 Single-Algorithm Lower Complexity Bounds with Universal Constants

Formalizes Theorem 2 of Yarmoshik, Rogozin, Kiselev, Dorin, Gasnikov,
and Kovalev, *Decentralized Optimization with Coupled Constraints* (`arXiv:2407.02020`), for a
single decentralized first-order algorithm on the united coupled optimization problem
(`UnitedOracleModel`) under full dual-friendly oracle access `{∇ \tilde{f}_i, ∇ \tilde{f}_i^*}`
across all `1 ≤ κ_A` and `1 ≤ κ_W`.

## Main declarations

* `exists_lowerBound_hardInstance`: Theorem 2 with explicit universal numerical constants
  `c_f = 1 / 32`, `c_A = 1 / 64`, `c_W = 1 / 1200` across all `0 < μ_f`, `2 * μ_f ≤ L_f`
  (`κ_f ≥ 2`), `0 < μ_A ≤ L_A` (`κ_A ≥ 1`), and `1 ≤ κ_W` for a single algorithm on
  `fullDualFriendlyOracleSpec`.
* `exists_universal_consts_lowerBound_hardInstance`: outer-quantified universal-constant statement
  (`∃ c_f c_A c_W > 0, ∀ μ_f L_f μ_A L_A κ_W, ...`).
* `exists_lowerBound_hardInstance_all_cond`: general-domain lower bound across all `0 < μ_f < L_f`
  (including `1 < L_f / μ_f < 2`), `0 < μ_A ≤ L_A`, and `1 ≤ κ_W`, with explicit `(L_f - μ_f) / L_f`
  prefactor scaling.
* `quadratic_one_gradStep_contraction`: 1-step steepest-descent contraction
  `‖x_1 - x^*‖² ≤ ((L_f - μ_f) / (L_f + μ_f))² ‖x^*‖²` showing that universal `Ω(√κ_f log(α₀ / ε))`
  constants require `κ_f = L_f / μ_f` bounded away from `1`.

## Source correspondence

* Section 5.2 & Theorem 2 (`\label{thm:lower_bounds}`, lines 601–650):
  `exists_lowerBound_hardInstance`, `exists_universal_consts_lowerBound_hardInstance`,
  `exists_lowerBound_hardInstance_all_cond`.
* Appendix C.4–C.5 (`\label{app:lower_bounds_proof}`, lines 1219–1276):
  `exists_lowerBound_hardInstance`, `quadratic_one_gradStep_contraction`.

## Formalization Notes

* In Theorem 2, universal constants independent of `(μ_f, L_f)` require `κ_f = L_f / μ_f` bounded
  away from `1` (`2 * μ_f ≤ L_f`, matching Appendix C.4 line 1221): as `L_f / μ_f → 1⁺`, 1 gradient
  step contracts squared distance to `x^*` by `((κ_f - 1) / (κ_f + 1))² → 0`
  (`quadratic_one_gradStep_contraction`).
* Across `1 ≤ κ_A < 3` (including `1 ≤ κ_A ≤ 3/2`, where Appendix C.3's `\hat{L}_A ≤ 0`), the
  coupled two-group tridiagonal block supplies the `√κ_A` and `√κ_W` lower bounds with universal
  constants, while for `3 ≤ κ_A` `hardDecayConst μ_A L_A ≤ 16` yields uniform constants on the first
  block.
-/

public section

open Filter Set SimpleGraph
open scoped InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2407_02020

private lemma coupled_tail_pow_le_eps {m : ℕ} (hm : 1 ≤ m) {G : SimpleGraph (Fin (3 * m))}
    {μ_f L_f μ_A L_A ε : ℝ} (hμf : 0 < μ_f) (hμLf : μ_f < L_f) (hμA : 0 < μ_A) (hμLA : μ_A ≤ L_A)
    (alg : FirstOrderDecentralizedAlg (3 * m) G (fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A))
    (K s M : ℕ) (hsM : 2 * s + 4 ≤ 10 + M)
    (hsupp : ∀ l : ℕ, s ≤ l → (alg.iterate K ⟨0, by omega⟩).ofLp.2 l = 0)
    (herr : ‖alg.iterate K ⟨0, by omega⟩ -
      fullHardSol m μ_f L_f μ_A L_A ⟨0, by omega⟩‖ ^ 2 ≤ ε) :
    let ρ_u := geomDecayRatio (coupledDecayParam μ_f L_f μ_A L_A)
    ((coupledLB μ_A L_A / (2 * L_f ^ 2)) * ρ_u ^ 10) * ρ_u ^ M ≤ ε := by
  intro ρ_u
  have hLf : 0 < L_f := hμf.trans hμLf
  have hLB_pos := coupledLB_pos hμA hμLA
  have hηu_pos := coupledDecayParam_pos hμf hμLf hμA hμLA
  have hρ := geomDecayRatio_mem_Ioo hηu_pos
  have herr_u := (norm_sq_coupled_le_of_fullHardSol hμf hμLf hμA hμLA
    (alg.iterate K ⟨0, by omega⟩) ⟨0, by omega⟩).trans herr
  have htail := norm_sq_coupledBlockSol_ge_of_support_bound hm (μ_f := μ_f)
    (β := coupledBeta μ_A L_A) hLf hLB_pos.le hρ.1 hρ.2 (alg.iterate K ⟨0, by omega⟩).ofLp.2 hsupp
  dsimp only at herr_u htail
  have hpow : ρ_u ^ (10 + M) ≤ ρ_u ^ (2 * s + 4) := pow_le_pow_of_le_one hρ.1.le hρ.2.le hsM
  calc ((coupledLB μ_A L_A / (2 * L_f ^ 2)) * ρ_u ^ 10) * ρ_u ^ M
      = (coupledLB μ_A L_A / (2 * L_f ^ 2)) * ρ_u ^ (10 + M) := by rw [pow_add]; ring
    _ ≤ (coupledLB μ_A L_A / (2 * L_f ^ 2)) * ρ_u ^ (2 * s + 4) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ ε := htail.trans herr_u

private lemma sqrt_two_le_three_halves : Real.sqrt 2 ≤ (3 / 2 : ℝ) :=
  (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ 2)).trans_eq
    (Real.sqrt_sq (by norm_num))

private lemma sqrt_three_le_two : Real.sqrt 3 ≤ (2 : ℝ) :=
  (Real.sqrt_le_sqrt (by norm_num : (3 : ℝ) ≤ 2 ^ 2)).trans_eq
    (Real.sqrt_sq (by norm_num))

/-- Parameterized core assembly for Theorem 2 given scale `s ∈ (0, 1]` controlling the coupled
decay bounds `-log ρ_u ≤ (16 / s) √(μ_f / L_f)` and (when `L_A < 3 μ_A`)
`-log ρ_u ≤ (32 / s) √(μ_A μ_f / (L_A L_f))`. -/
private theorem exists_lowerBound_of_scale {μ_f L_f μ_A L_A κ_W s : ℝ}
    (hμf : 0 < μ_f) (hμLf : μ_f < L_f) (hμA : 0 < μ_A) (hμLA : μ_A ≤ L_A) (hκW : 1 ≤ κ_W)
    (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hlog_grad : -Real.log (geomDecayRatio (coupledDecayParam μ_f L_f μ_A L_A)) ≤
      (16 / s) * Real.sqrt (μ_f / L_f))
    (hlog_smallA : L_A < 3 * μ_A →
      -Real.log (geomDecayRatio (coupledDecayParam μ_f L_f μ_A L_A)) ≤
        (32 / s) * Real.sqrt (μ_A * μ_f / (L_A * L_f))) :
    ∃ (m : ℕ) (hm : 1 ≤ m) (G : SimpleGraph (Fin (3 * m)))
      (W : Matrix (Fin (3 * m)) (Fin (3 * m)) ℝ) (α₀ : ℝ),
      let W_op := W.toEuclideanLin.toContinuousLinearMap
      IsGossipMatrix G (lambdaMinPos W_op ^ 2) (lambdaMax W_op ^ 2) W ∧
      lambdaMax W_op / lambdaMinPos W_op = κ_W ∧
      0 < α₀ ∧
      (∑ i : Fin (3 * m),
        fullConstraintOp m μ_A L_A i (fullHardSol m μ_f L_f μ_A L_A i) = 0) ∧
      IsMinOn
        (fun w : Fin (3 * m) → UnitedPrimalSpace ↦
          ∑ i : Fin (3 * m), fullHardObj m μ_f L_f μ_A L_A i (w i))
        {w : Fin (3 * m) → UnitedPrimalSpace |
          ∑ i : Fin (3 * m), fullConstraintOp m μ_A L_A i (w i) = 0}
        (fullHardSol m μ_f L_f μ_A L_A) ∧
      ∀ (A_alg : FirstOrderDecentralizedAlg (3 * m) G
          (fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A)) (t_step : ℕ) {ε : ℝ},
        0 < ε → ε ≤ α₀ →
        ‖A_alg.iterate t_step ⟨0, by omega⟩ -
            fullHardSol m μ_f L_f μ_A L_A ⟨0, by omega⟩‖ ^ 2 ≤ ε →
        (s / 32) * Real.sqrt (L_f / μ_f) * Real.log (α₀ / ε) ≤
            (gradRoundCount A_alg.sched t_step : ℝ) ∧
          (s / 64) * Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) * Real.log (α₀ / ε) ≤
            (matMulRoundCount A_alg.sched t_step : ℝ) ∧
          (s / 1200) * Real.sqrt κ_W * Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
              Real.log (α₀ / ε) ≤
            (commRoundCount A_alg.sched t_step : ℝ) := by
  have hLf : 0 < L_f := hμf.trans hμLf
  have hLA_pos : 0 < L_A := hμA.trans_le hμLA
  have hLB_pos := coupledLB_pos hμA hμLA
  have hηu_pos := coupledDecayParam_pos hμf hμLf hμA hμLA
  set ρ_u := geomDecayRatio (coupledDecayParam μ_f L_f μ_A L_A)
  have hρu := geomDecayRatio_mem_Ioo hηu_pos
  set α_u := (coupledLB μ_A L_A / (2 * L_f ^ 2)) * ρ_u ^ 10
  have hαu_pos : 0 < α_u := mul_pos (by positivity) (pow_pos hρu.1 10)
  set ρ_x := geomDecayRatio (hardDecayParam μ_f L_f μ_A L_A)
  set α₀ : ℝ := if 3 * μ_A ≤ L_A then
      min α_u ((hatMuA μ_A / L_f ^ 2) * (ρ_x ^ 8 / (1 - ρ_x ^ 2)))
    else α_u
  have hα₀_pos : 0 < α₀ := by
    dsimp [α₀]
    split_ifs with hLA3
    · have hhatL : 0 < hatLA μ_A L_A := by rw [hatLA_def]; linarith
      have hηx_pos : 0 < hardDecayParam μ_f L_f μ_A L_A := by
        rw [hardDecayParam_def, hatMuA_def]; positivity
      have hρx := geomDecayRatio_mem_Ioo hηx_pos
      have h1ρx : 0 < 1 - ρ_x ^ 2 := sub_pos.mpr (pow_lt_one₀ hρx.1.le hρx.2 two_ne_zero)
      exact lt_min hαu_pos (mul_pos (by rw [hatMuA_def]; positivity)
        (div_pos (pow_pos hρx.1 8) h1ρx))
    · exact hαu_pos
  have hα₀_le_u : α₀ ≤ α_u := by dsimp [α₀]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  have hsqf : Real.sqrt (L_f / μ_f) * Real.sqrt (μ_f / L_f) = 1 := by
    rw [← Real.sqrt_mul (by positivity),
      show (L_f / μ_f) * (μ_f / L_f) = 1 by field_simp [hμf.ne', hLf.ne'], Real.sqrt_one]
  have hsqAf : Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
      Real.sqrt (μ_A * μ_f / (L_A * L_f)) = 1 := by
    have h1 : Real.sqrt (μ_A * μ_f / (L_A * L_f)) =
        Real.sqrt (μ_A / L_A) * Real.sqrt (μ_f / L_f) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    have hsqA : Real.sqrt (L_A / μ_A) * Real.sqrt (μ_A / L_A) = 1 := by
      rw [← Real.sqrt_mul (by positivity),
        show (L_A / μ_A) * (μ_A / L_A) = 1 by field_simp [hμA.ne', hLA_pos.ne'], Real.sqrt_one]
    rw [h1]
    calc Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
          (Real.sqrt (μ_A / L_A) * Real.sqrt (μ_f / L_f))
        = (Real.sqrt (L_A / μ_A) * Real.sqrt (μ_A / L_A)) *
            (Real.sqrt (L_f / μ_f) * Real.sqrt (μ_f / L_f)) := by ring
      _ = 1 := by rw [hsqA, hsqf]; ring
  have hgrad_all : ∀ {m : ℕ} (hm : 1 ≤ m) {G : SimpleGraph (Fin (3 * m))}
      (alg : FirstOrderDecentralizedAlg (3 * m) G
        (fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A)) (K : ℕ) {ε : ℝ},
      0 < ε → ε ≤ α₀ →
      ‖alg.iterate K ⟨0, by omega⟩ - fullHardSol m μ_f L_f μ_A L_A ⟨0, by omega⟩‖ ^ 2 ≤ ε →
      (s / 32) * Real.sqrt (L_f / μ_f) * Real.log (α₀ / ε) ≤
        (gradRoundCount alg.sched K : ℝ) := by
    intro m hm G alg K ε hε0 hεα₀ herr
    set r_f := gradRoundCount alg.sched K
    have hpow := coupled_tail_pow_le_eps hm hμf hμLf hμA hμLA alg K r_f (2 * r_f) (by omega)
      (fun l hl ↦ iterate_snd_eq_zero_of_gradRoundCount_le alg K ⟨0, by omega⟩ hl) herr
    have hlog := (Real.log_le_log (div_pos hα₀_pos hε0)
      (div_le_div_of_nonneg_right hα₀_le_u hε0.le)).trans <|
      (geom_pow_le_eps_imp_exponent_ge hρu.1 hρu.2 hαu_pos hε0 (hεα₀.trans hα₀_le_u) hpow).trans
        (mul_le_mul_of_nonneg_left hlog_grad (Nat.cast_nonneg (2 * r_f)))
    push_cast at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ s * Real.sqrt (L_f / μ_f))
    have hcancel : s * Real.sqrt (L_f / μ_f) *
        (2 * (r_f : ℝ) * ((16 / s) * Real.sqrt (μ_f / L_f))) = 32 * (r_f : ℝ) := by
      calc s * Real.sqrt (L_f / μ_f) * (2 * (r_f : ℝ) * ((16 / s) * Real.sqrt (μ_f / L_f)))
          = 32 * (r_f : ℝ) * (s * (1 / s)) *
              (Real.sqrt (L_f / μ_f) * Real.sqrt (μ_f / L_f)) := by ring
        _ = 32 * (r_f : ℝ) := by rw [mul_one_div_cancel hs0.ne', hsqf]; ring
    rw [hcancel] at hmul; linarith
  have hmatMul_all : ∀ {m : ℕ} (hm : 1 ≤ m) {G : SimpleGraph (Fin (3 * m))}
      (alg : FirstOrderDecentralizedAlg (3 * m) G
        (fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A)) (K : ℕ) {ε : ℝ},
      0 < ε → ε ≤ α₀ →
      ‖alg.iterate K ⟨0, by omega⟩ - fullHardSol m μ_f L_f μ_A L_A ⟨0, by omega⟩‖ ^ 2 ≤ ε →
      (s / 64) * Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) * Real.log (α₀ / ε) ≤
        (matMulRoundCount alg.sched K : ℝ) := by
    intro m hm G alg K ε hε0 hεα₀ herr
    by_cases hLA3 : 3 * μ_A ≤ L_A
    · have hgt : (3 / 2 : ℝ) * μ_A < L_A := by linarith
      have hhatL : 0 < hatLA μ_A L_A := by rw [hatLA_def]; linarith
      have hηx_pos : 0 < hardDecayParam μ_f L_f μ_A L_A := by
        rw [hardDecayParam_def, hatMuA_def]; positivity
      have hρx := geomDecayRatio_mem_Ioo hηx_pos
      have h1ρx : 0 < 1 - ρ_x ^ 2 := sub_pos.mpr (pow_lt_one₀ hρx.1.le hρx.2 two_ne_zero)
      set α_x6 := (hatMuA μ_A / L_f ^ 2) * (ρ_x ^ 6 / (1 - ρ_x ^ 2))
      set α_x8 := (hatMuA μ_A / L_f ^ 2) * (ρ_x ^ 8 / (1 - ρ_x ^ 2))
      have hα₀_le_x8 : α₀ ≤ α_x8 := by simp [α₀, hLA3, α_x8]
      have hx8_le_x6 : α_x8 ≤ α_x6 := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (pow_le_pow_of_le_one hρx.1.le hρx.2.le (by omega)) h1ρx.le)
        (by rw [hatMuA_def]; positivity)
      have herr_x : ‖(projectAlgFst hgt alg).iterate K ⟨0, by omega⟩ -
          hardPrimalSol m μ_f L_f μ_A L_A
            (geomSeqHilbert ρ_x (by rw [abs_of_pos hρx.1]; exact hρx.2)) ⟨0, by omega⟩‖ ^ 2 ≤
          ε := by
        simpa using (norm_sq_hard_le_of_fullHardSol hμf hμLf.le hμA hgt
          (alg.iterate K ⟨0, by omega⟩) ⟨0, by omega⟩).trans herr
      have hbd := matMulRoundCount_ge_of_hardInstance hm G hμf hμLf.le hμA hgt
        (projectAlgFst hgt alg) K hε0 (hεα₀.trans (hα₀_le_x8.trans hx8_le_x6)) herr_x
      dsimp only at hbd
      rw [projectAlgFst_sched] at hbd
      have hC16 := hardDecayConst_le_sixteen hμA hLA3
      have hC_pos : 0 < hardDecayConst μ_A L_A := by rw [hardDecayConst_def]; dsimp only; positivity
      have hc_le : s / 64 ≤ 1 / (2 * hardDecayConst μ_A L_A) :=
        (div_le_div_of_nonneg_right hs1 (by norm_num)).trans
          (one_div_le_one_div_of_le (by positivity) (by linarith))
      have hlog_le := Real.log_le_log (div_pos hα₀_pos hε0)
        (div_le_div_of_nonneg_right (hα₀_le_x8.trans hx8_le_x6) hε0.le)
      have hlog_nn : 0 ≤ Real.log (α₀ / ε) := Real.log_nonneg ((one_le_div hε0).mpr hεα₀)
      calc (s / 64) * Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) * Real.log (α₀ / ε)
          ≤ (1 / (2 * hardDecayConst μ_A L_A)) * Real.sqrt (L_A / μ_A) *
              Real.sqrt (L_f / μ_f) * Real.log (α_x6 / ε) := by gcongr
        _ ≤ (matMulRoundCount alg.sched K : ℝ) := hbd
    · have hLA3' : L_A < 3 * μ_A := lt_of_not_ge hLA3
      set r_mm := matMulRoundCount alg.sched K
      have hpow := coupled_tail_pow_le_eps hm hμf hμLf hμA hμLA alg K (1 + r_mm) (2 * r_mm)
        (by omega) (fun l hl ↦ iterate_snd_eq_zero_of_one_add_matMul_le alg K ⟨0, by omega⟩ hl) herr
      have hlog := (Real.log_le_log (div_pos hα₀_pos hε0)
        (div_le_div_of_nonneg_right hα₀_le_u hε0.le)).trans <|
        (geom_pow_le_eps_imp_exponent_ge hρu.1 hρu.2 hαu_pos hε0 (hεα₀.trans hα₀_le_u) hpow).trans
          (mul_le_mul_of_nonneg_left (hlog_smallA hLA3') (Nat.cast_nonneg (2 * r_mm)))
      push_cast at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog
        (show 0 ≤ s * Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) by positivity)
      have hcancel : s * Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
          (2 * (r_mm : ℝ) * ((32 / s) * Real.sqrt (μ_A * μ_f / (L_A * L_f)))) =
          64 * (r_mm : ℝ) := by
        calc s * Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
              (2 * (r_mm : ℝ) * ((32 / s) * Real.sqrt (μ_A * μ_f / (L_A * L_f))))
            = 64 * (r_mm : ℝ) * (s * (1 / s)) *
                (Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
                  Real.sqrt (μ_A * μ_f / (L_A * L_f))) := by ring
          _ = 64 * (r_mm : ℝ) := by rw [mul_one_div_cancel hs0.ne', hsqAf]; ring
      rw [hcancel] at hmul
      linarith [show (s / 64) * Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
        Real.log (α₀ / ε) = (1 / 64 : ℝ) *
          (s * Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) * Real.log (α₀ / ε)) by ring]
  by_cases hκW3 : 3 ≤ κ_W
  · obtain ⟨m, hm, a, ha, hcond, hsqrtW⟩ := exists_weightedPathLapMatrix_condRatio_eq hκW3
    let G := SimpleGraph.pathGraph (3 * m)
    let W := weightedPathLapMatrix (3 * m) a
    have hn2 : 2 ≤ 3 * m := by omega
    have hgossip := isGossipMatrix_weightedPathLapMatrix hn2 ha
    have hratio : lambdaMax W.toEuclideanLin.toContinuousLinearMap /
        lambdaMinPos W.toEuclideanLin.toContinuousLinearMap = κ_W := by
      rw [lambdaMax_def, lambdaMinPos_def]; exact hcond
    refine ⟨m, hm, G, W, α₀, hgossip, hratio, hα₀_pos,
      sum_fullConstraintOp_fullHardSol m hμf hμLf hμA hμLA,
      isMinOn_fullHardSol m hμf hμLf hμA hμLA, fun alg K {ε} hε0 hεα₀ herr ↦
        ⟨hgrad_all hm alg K hε0 hεα₀ herr, hmatMul_all hm alg K hε0 hεα₀ herr, ?_⟩⟩
    by_cases hLA3 : 3 * μ_A ≤ L_A
    · have hgt : (3 / 2 : ℝ) * μ_A < L_A := by linarith
      have hhatL : 0 < hatLA μ_A L_A := by rw [hatLA_def]; linarith
      have hηx_pos : 0 < hardDecayParam μ_f L_f μ_A L_A := by
        rw [hardDecayParam_def, hatMuA_def]; positivity
      have hρx := geomDecayRatio_mem_Ioo hηx_pos
      have h1ρx : 0 < 1 - ρ_x ^ 2 := sub_pos.mpr (pow_lt_one₀ hρx.1.le hρx.2 two_ne_zero)
      set α_x6 := (hatMuA μ_A / L_f ^ 2) * (ρ_x ^ 6 / (1 - ρ_x ^ 2))
      set α_x8 := (hatMuA μ_A / L_f ^ 2) * (ρ_x ^ 8 / (1 - ρ_x ^ 2))
      have hα₀_le_x8 : α₀ ≤ α_x8 := by simp [α₀, hLA3, α_x8]
      have hx8_le_x6 : α_x8 ≤ α_x6 := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (pow_le_pow_of_le_one hρx.1.le hρx.2.le (by omega)) h1ρx.le)
        (by rw [hatMuA_def]; positivity)
      have herr_x : ‖(projectAlgFst hgt alg).iterate K ⟨0, by omega⟩ -
          hardPrimalSol m μ_f L_f μ_A L_A
            (geomSeqHilbert ρ_x (by rw [abs_of_pos hρx.1]; exact hρx.2)) ⟨0, by omega⟩‖ ^ 2 ≤
          ε := by
        simpa using (norm_sq_hard_le_of_fullHardSol hμf hμLf.le hμA hgt
          (alg.iterate K ⟨0, by omega⟩) ⟨0, by omega⟩).trans herr
      have hbd := commRoundCount_ge_of_pathGraph_hardInstance hm hμf hμLf.le hμA hgt
        (by linarith) hsqrtW (projectAlgFst hgt alg) K hε0
        (hεα₀.trans (hα₀_le_x8.trans hx8_le_x6)) herr_x
      dsimp only at hbd
      rw [projectAlgFst_sched] at hbd
      have hC16 := hardDecayConst_le_sixteen hμA hLA3
      have hC_pos : 0 < hardDecayConst μ_A L_A := by rw [hardDecayConst_def]; dsimp only; positivity
      have hden : 24 * Real.sqrt 2 * hardDecayConst μ_A L_A ≤ 1200 := by
        calc 24 * Real.sqrt 2 * hardDecayConst μ_A L_A
            ≤ 24 * (3 / 2) * 16 := mul_le_mul
              (mul_le_mul_of_nonneg_left sqrt_two_le_three_halves (by norm_num))
              hC16 hC_pos.le (by norm_num)
          _ ≤ 1200 := by norm_num
      have hc_le : s / 1200 ≤ 1 / (24 * Real.sqrt 2 * hardDecayConst μ_A L_A) :=
        (div_le_div_of_nonneg_right hs1 (by norm_num)).trans
          (one_div_le_one_div_of_le (by positivity) hden)
      have hlog_le := Real.log_le_log (div_pos hα₀_pos hε0)
        (div_le_div_of_nonneg_right (hα₀_le_x8.trans hx8_le_x6) hε0.le)
      have hlog_nn : 0 ≤ Real.log (α₀ / ε) := Real.log_nonneg ((one_le_div hε0).mpr hεα₀)
      calc (s / 1200) * Real.sqrt κ_W * Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
            Real.log (α₀ / ε)
          ≤ (1 / (24 * Real.sqrt 2 * hardDecayConst μ_A L_A)) * Real.sqrt κ_W *
              Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) * Real.log (α_x6 / ε) := by gcongr
        _ ≤ (commRoundCount alg.sched K : ℝ) := hbd
    · have hLA3' : L_A < 3 * μ_A := lt_of_not_ge hLA3
      set q := commRoundCount alg.sched K
      set M := 2 * (q / (m + 1))
      have hpow := coupled_tail_pow_le_eps hm hμf hμLf hμA hμLA alg K (2 + q / (m + 1)) M
        (by omega) (fun l hl ↦ iterate_snd_eq_zero_of_two_add_comm_div_le alg K ⟨0, by omega⟩ hl)
        herr
      have hlog := (Real.log_le_log (div_pos hα₀_pos hε0)
        (div_le_div_of_nonneg_right hα₀_le_u hε0.le)).trans <|
        (geom_pow_le_eps_imp_exponent_ge hρu.1 hρu.2 hαu_pos hε0 (hεα₀.trans hα₀_le_u) hpow).trans
          (mul_le_mul_of_nonneg_left (hlog_smallA hLA3') (Nat.cast_nonneg M))
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiv : ((q / (m + 1) : ℕ) : ℝ) * ((m : ℝ) + 1) ≤ (q : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self q (m + 1)
      have hdiv' : ((q / (m + 1) : ℕ) : ℝ) ≤ (q : ℝ) / (m : ℝ) :=
        ((le_div_iff₀ (by linarith)).mpr hdiv).trans
          (div_le_div_of_nonneg_left (Nat.cast_nonneg q) hm_pos (by linarith))
      have hsqW_pos : 0 < Real.sqrt κ_W := Real.sqrt_pos.mpr (by linarith)
      have hsqrtW' : Real.sqrt κ_W ≤ 4 * Real.sqrt 2 * (3 * (m : ℝ)) := by
        simpa [Nat.cast_mul] using hsqrtW
      have hM_le : (M : ℝ) ≤ 24 * Real.sqrt 2 * (q : ℝ) / Real.sqrt κ_W := by
        dsimp [M]; push_cast
        calc 2 * ((q / (m + 1) : ℕ) : ℝ) ≤ 2 * ((q : ℝ) / (m : ℝ)) := by linarith
          _ = 6 * (q : ℝ) / (3 * (m : ℝ)) := by field_simp [hm_pos.ne']; ring
          _ ≤ 6 * (q : ℝ) / (Real.sqrt κ_W / (4 * Real.sqrt 2)) := by
              refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
              rw [div_le_iff₀ (by positivity)]; linarith
          _ = 24 * Real.sqrt 2 * (q : ℝ) / Real.sqrt κ_W := by field_simp [hsqW_pos.ne']; ring
      have hlog2 := hlog.trans (mul_le_mul_of_nonneg_right hM_le (by positivity))
      have hmul := mul_le_mul_of_nonneg_left hlog2
        (show 0 ≤ s * Real.sqrt κ_W * Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) by positivity)
      have hcancel : s * Real.sqrt κ_W * Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
          ((24 * Real.sqrt 2 * (q : ℝ) / Real.sqrt κ_W) *
            ((32 / s) * Real.sqrt (μ_A * μ_f / (L_A * L_f)))) =
          (768 * Real.sqrt 2) * (q : ℝ) := by
        calc s * Real.sqrt κ_W * Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
              ((24 * Real.sqrt 2 * (q : ℝ) / Real.sqrt κ_W) *
                ((32 / s) * Real.sqrt (μ_A * μ_f / (L_A * L_f))))
            = (Real.sqrt κ_W / Real.sqrt κ_W) * (s * (1 / s)) * (768 * Real.sqrt 2 * (q : ℝ)) *
                (Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
                  Real.sqrt (μ_A * μ_f / (L_A * L_f))) := by ring
          _ = (768 * Real.sqrt 2) * (q : ℝ) := by
              rw [div_self hsqW_pos.ne', mul_one_div_cancel hs0.ne', hsqAf]; ring
      rw [hcancel] at hmul
      have h768 : 768 * Real.sqrt 2 ≤ 1200 := by linarith [sqrt_two_le_three_halves]
      have h1200q : (768 * Real.sqrt 2) * (q : ℝ) ≤ 1200 * (q : ℝ) :=
        mul_le_mul_of_nonneg_right h768 (Nat.cast_nonneg q)
      have hrew : (s / 1200) * Real.sqrt κ_W * Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
          Real.log (α₀ / ε) = (1 / 1200 : ℝ) *
            (s * Real.sqrt κ_W * Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
              Real.log (α₀ / ε)) := by ring
      linarith
  · have hκW3' : κ_W < 3 := lt_of_not_ge hκW3
    obtain ⟨w, hw, hcond⟩ := exists_weightedCompleteThreeLapMatrix_condRatio_eq ⟨hκW, hκW3'⟩
    let G : SimpleGraph (Fin (3 * 1)) := ⊤
    let W : Matrix (Fin (3 * 1)) (Fin (3 * 1)) ℝ := weightedCompleteThreeLapMatrix w
    have hgossip : IsGossipMatrix G
        (lambdaMinPos W.toEuclideanLin.toContinuousLinearMap ^ 2)
        (lambdaMax W.toEuclideanLin.toContinuousLinearMap ^ 2) W :=
      isGossipMatrix_weightedCompleteThreeLapMatrix hw
    have hratio : lambdaMax W.toEuclideanLin.toContinuousLinearMap /
        lambdaMinPos W.toEuclideanLin.toContinuousLinearMap = κ_W := by
      rw [lambdaMax_def, lambdaMinPos_def]; exact hcond
    refine ⟨1, le_rfl, G, W, α₀, hgossip, hratio, hα₀_pos,
      sum_fullConstraintOp_fullHardSol 1 hμf hμLf hμA hμLA,
      isMinOn_fullHardSol 1 hμf hμLf hμA hμLA, fun alg K {ε} hε0 hεα₀ herr ↦
        ⟨hgrad_all le_rfl alg K hε0 hεα₀ herr, hmatMul_all le_rfl alg K hε0 hεα₀ herr, ?_⟩⟩
    by_cases hLA3 : 3 * μ_A ≤ L_A
    · have hgt : (3 / 2 : ℝ) * μ_A < L_A := by linarith
      have hhatL : 0 < hatLA μ_A L_A := by rw [hatLA_def]; linarith
      have hηx_pos : 0 < hardDecayParam μ_f L_f μ_A L_A := by
        rw [hardDecayParam_def, hatMuA_def]; positivity
      have hρx := geomDecayRatio_mem_Ioo hηx_pos
      have h1ρx : 0 < 1 - ρ_x ^ 2 := sub_pos.mpr (pow_lt_one₀ hρx.1.le hρx.2 two_ne_zero)
      set α_x6 := (hatMuA μ_A / L_f ^ 2) * (ρ_x ^ 6 / (1 - ρ_x ^ 2))
      set α_x8 := (hatMuA μ_A / L_f ^ 2) * (ρ_x ^ 8 / (1 - ρ_x ^ 2))
      have hα₀_le_x8 : α₀ ≤ α_x8 := by simp [α₀, hLA3, α_x8]
      have hx8_le_x6 : α_x8 ≤ α_x6 := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (pow_le_pow_of_le_one hρx.1.le hρx.2.le (by omega)) h1ρx.le)
        (by rw [hatMuA_def]; positivity)
      have herr_x : ‖(projectAlgFst hgt alg).iterate K 0 -
          hardPrimalSol 1 μ_f L_f μ_A L_A
            (geomSeqHilbert ρ_x (by rw [abs_of_pos hρx.1]; exact hρx.2)) 0‖ ^ 2 ≤ ε := by
        have herr0 : ‖alg.iterate K 0 - fullHardSol 1 μ_f L_f μ_A L_A 0‖ ^ 2 ≤ ε := herr
        simpa using (norm_sq_hard_le_of_fullHardSol hμf hμLf.le hμA hgt
          (alg.iterate K 0) 0).trans herr0
      have hbd := commRoundCount_ge_of_completeThree_hardInstance hμf hμLf.le hμA hgt hκW hκW3'.le
        (projectAlgFst hgt alg) K hε0 (hεα₀.trans hα₀_le_x8) herr_x
      dsimp only at hbd
      rw [projectAlgFst_sched] at hbd
      have hC16 := hardDecayConst_le_sixteen hμA hLA3
      have hC_pos : 0 < hardDecayConst μ_A L_A := by rw [hardDecayConst_def]; dsimp only; positivity
      have hden : 8 * Real.sqrt 3 * hardDecayConst μ_A L_A ≤ 1200 := by
        calc 8 * Real.sqrt 3 * hardDecayConst μ_A L_A
            ≤ 8 * 2 * 16 := mul_le_mul
              (mul_le_mul_of_nonneg_left sqrt_three_le_two (by norm_num))
              hC16 hC_pos.le (by norm_num)
          _ ≤ 1200 := by norm_num
      have hc_le : s / 1200 ≤ 1 / (8 * Real.sqrt 3 * hardDecayConst μ_A L_A) :=
        (div_le_div_of_nonneg_right hs1 (by norm_num)).trans
          (one_div_le_one_div_of_le (by positivity) hden)
      have hlog_le := Real.log_le_log (div_pos hα₀_pos hε0)
        (div_le_div_of_nonneg_right (hα₀_le_x8.trans hx8_le_x6) hε0.le)
      have hlog_nn : 0 ≤ Real.log (α₀ / ε) := Real.log_nonneg ((one_le_div hε0).mpr hεα₀)
      calc (s / 1200) * Real.sqrt κ_W * Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
            Real.log (α₀ / ε)
          ≤ (1 / (8 * Real.sqrt 3 * hardDecayConst μ_A L_A)) * Real.sqrt κ_W *
              Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) * Real.log (α_x6 / ε) := by gcongr
        _ ≤ (commRoundCount alg.sched K : ℝ) := hbd
    · have hLA3' : L_A < 3 * μ_A := lt_of_not_ge hLA3
      set q := commRoundCount alg.sched K
      have h0_lt : (⟨0, by omega⟩ : Fin (3 * 1)).val < 1 := by decide
      have hpow := coupled_tail_pow_le_eps (m := 1) le_rfl hμf hμLf hμA hμLA alg K (1 + 2 * q)
        (4 * q) (by omega)
        (fun l hl ↦ iterate_snd_eq_zero_of_one_add_two_mul_comm_le alg K h0_lt hl) herr
      have hlog := (Real.log_le_log (div_pos hα₀_pos hε0)
        (div_le_div_of_nonneg_right hα₀_le_u hε0.le)).trans <|
        (geom_pow_le_eps_imp_exponent_ge hρu.1 hρu.2 hαu_pos hε0 (hεα₀.trans hα₀_le_u) hpow).trans
          (mul_le_mul_of_nonneg_left (hlog_smallA hLA3') (Nat.cast_nonneg (4 * q)))
      push_cast at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog
        (show 0 ≤ s * Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) by positivity)
      have hcancel : s * Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
          (4 * (q : ℝ) * ((32 / s) * Real.sqrt (μ_A * μ_f / (L_A * L_f)))) = 128 * (q : ℝ) := by
        calc s * Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
              (4 * (q : ℝ) * ((32 / s) * Real.sqrt (μ_A * μ_f / (L_A * L_f))))
            = 128 * (q : ℝ) * (s * (1 / s)) *
                (Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
                  Real.sqrt (μ_A * μ_f / (L_A * L_f))) := by ring
          _ = 128 * (q : ℝ) := by rw [mul_one_div_cancel hs0.ne', hsqAf]; ring
      rw [hcancel] at hmul
      have hsqW_le : Real.sqrt κ_W ≤ 2 :=
        (Real.sqrt_le_sqrt hκW3'.le).trans sqrt_three_le_two
      have hlog_nn : 0 ≤ Real.log (α₀ / ε) := Real.log_nonneg ((one_le_div hε0).mpr hεα₀)
      have hprod_nn : 0 ≤ s * Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
          Real.log (α₀ / ε) := by positivity
      calc (s / 1200) * Real.sqrt κ_W * Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
            Real.log (α₀ / ε)
          = (1 / 1200 : ℝ) * Real.sqrt κ_W * (s * Real.sqrt (L_A / μ_A) *
              Real.sqrt (L_f / μ_f) * Real.log (α₀ / ε)) := by ring
        _ ≤ (1 / 1200 : ℝ) * 2 * (s * Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
              Real.log (α₀ / ε)) := by
              have := mul_le_mul_of_nonneg_right hsqW_le hprod_nn
              linarith
        _ ≤ (1 / 128 : ℝ) * (s * Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
              Real.log (α₀ / ε)) := by linarith
        _ ≤ (q : ℝ) := by linarith

private lemma neg_log_coupled_scale {μ_f L_f μ_A L_A : ℝ}
    (hμf : 0 < μ_f) (hμLf : μ_f < L_f) (hμA : 0 < μ_A) (hμLA : μ_A ≤ L_A) :
    let δ_f := (L_f - μ_f) / L_f;
    -Real.log (geomDecayRatio (coupledDecayParam μ_f L_f μ_A L_A)) ≤
        (16 / δ_f) * Real.sqrt (μ_f / L_f) ∧
      (L_A < 3 * μ_A →
        -Real.log (geomDecayRatio (coupledDecayParam μ_f L_f μ_A L_A)) ≤
          (32 / δ_f) * Real.sqrt (μ_A * μ_f / (L_A * L_f))) := by
  intro δ_f
  have hLf : 0 < L_f := hμf.trans hμLf
  have hLA_pos : 0 < L_A := hμA.trans_le hμLA
  have hgap : 0 < L_f - μ_f := sub_pos.mpr hμLf
  have hδ_pos : 0 < δ_f := div_pos hgap hLf
  have hδ_lt_one : δ_f < 1 := (div_lt_one hLf).mpr (by linarith)
  have hLB_pos := coupledLB_pos hμA hμLA
  have hηu_pos := coupledDecayParam_pos hμf hμLf hμA hμLA
  have hδ_sq_le : 1 / Real.sqrt δ_f ≤ 1 / δ_f :=
    one_div_le_one_div_of_le hδ_pos (by
      have h1 : δ_f = Real.sqrt δ_f * Real.sqrt δ_f := (Real.mul_self_sqrt hδ_pos.le).symm
      have h2 : Real.sqrt δ_f ≤ 1 := Real.sqrt_le_one.mpr hδ_lt_one.le
      nlinarith [Real.sqrt_nonneg δ_f])
  refine ⟨?_, fun hLA3 ↦ ?_⟩
  · have hLB_ge := muA_le_coupledLB hμA hμLA
    have hη_le : coupledDecayParam μ_f L_f μ_A L_A ≤ (3 / δ_f) * (μ_f / L_f) := by
      rw [coupledDecayParam_def]; dsimp [δ_f]
      rw [div_le_iff₀ (mul_pos hLB_pos hgap)]
      have h1 : 3 * μ_A * μ_f = (3 / ((L_f - μ_f) / L_f)) * (μ_f / L_f) * (μ_A * (L_f - μ_f)) := by
        field_simp [hLf.ne', hgap.ne']
      rw [h1]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLB_ge hgap.le) (by positivity)
    have hratio_le : μ_f / L_f ≤ 1 := (div_le_one hLf).mpr hμLf.le
    have hsq_eq : Real.sqrt (μ_f / L_f) * Real.sqrt (μ_f / L_f) = μ_f / L_f :=
      Real.mul_self_sqrt (by positivity)
    have hsr_le : Real.sqrt (μ_f / L_f) ≤ 1 := Real.sqrt_le_one.mpr hratio_le
    have h2η : 2 * coupledDecayParam μ_f L_f μ_A L_A ≤ (6 / δ_f) * (μ_f / L_f) :=
      calc 2 * coupledDecayParam μ_f L_f μ_A L_A
          ≤ 2 * ((3 / δ_f) * (μ_f / L_f)) := by linarith
        _ = (6 / δ_f) * (μ_f / L_f) := by ring
    have h1 : Real.sqrt (2 * coupledDecayParam μ_f L_f μ_A L_A) ≤
        (3 / δ_f) * Real.sqrt (μ_f / L_f) := by
      calc Real.sqrt (2 * coupledDecayParam μ_f L_f μ_A L_A)
          ≤ Real.sqrt ((6 / δ_f) * (μ_f / L_f)) := Real.sqrt_le_sqrt h2η
        _ = (Real.sqrt 6 / Real.sqrt δ_f) * Real.sqrt (μ_f / L_f) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num)]
        _ ≤ (3 * (1 / δ_f)) * Real.sqrt (μ_f / L_f) := by
            have hs6 : Real.sqrt 6 ≤ 3 :=
              (Real.sqrt_le_sqrt (by norm_num : (6 : ℝ) ≤ 3 ^ 2)).trans_eq
                (Real.sqrt_sq (by norm_num))
            have hdiv : Real.sqrt 6 / Real.sqrt δ_f ≤ 3 * (1 / δ_f) := by
              rw [div_eq_mul_one_div]
              exact mul_le_mul hs6 hδ_sq_le (by positivity) (by norm_num)
            exact mul_le_mul_of_nonneg_right hdiv (Real.sqrt_nonneg _)
        _ = (3 / δ_f) * Real.sqrt (μ_f / L_f) := by ring
    have h2 : 2 * coupledDecayParam μ_f L_f μ_A L_A ≤ (6 / δ_f) * Real.sqrt (μ_f / L_f) := by
      calc 2 * coupledDecayParam μ_f L_f μ_A L_A ≤ (6 / δ_f) * (μ_f / L_f) := h2η
        _ = (6 / δ_f) * (Real.sqrt (μ_f / L_f) * Real.sqrt (μ_f / L_f)) := by rw [hsq_eq]
        _ ≤ (6 / δ_f) * (1 * Real.sqrt (μ_f / L_f)) := by gcongr
        _ = (6 / δ_f) * Real.sqrt (μ_f / L_f) := by ring
    calc -Real.log (geomDecayRatio (coupledDecayParam μ_f L_f μ_A L_A))
        ≤ Real.sqrt (2 * coupledDecayParam μ_f L_f μ_A L_A) +
            2 * coupledDecayParam μ_f L_f μ_A L_A := neg_log_geomDecayRatio_le hηu_pos
      _ ≤ (3 / δ_f) * Real.sqrt (μ_f / L_f) + (6 / δ_f) * Real.sqrt (μ_f / L_f) :=
          add_le_add h1 h2
      _ = (9 / δ_f) * Real.sqrt (μ_f / L_f) := by ring
      _ ≤ (16 / δ_f) * Real.sqrt (μ_f / L_f) := by gcongr; norm_num
  · have hLB_ge := half_LA_le_coupledLB_of_lt_three hLA_pos.le hLA3
    have hη_le : coupledDecayParam μ_f L_f μ_A L_A ≤ (6 / δ_f) * (μ_A * μ_f / (L_A * L_f)) := by
      rw [coupledDecayParam_def]; dsimp [δ_f]
      rw [div_le_iff₀ (mul_pos hLB_pos hgap)]
      have h1 : 3 * μ_A * μ_f =
          (6 / ((L_f - μ_f) / L_f)) * (μ_A * μ_f / (L_A * L_f)) *
            (((1 / 2 : ℝ) * L_A) * (L_f - μ_f)) := by
        field_simp [hLA_pos.ne', hLf.ne', hgap.ne']; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLB_ge hgap.le) (by positivity)
    have hratio_le : μ_A * μ_f / (L_A * L_f) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have hsq_eq : Real.sqrt (μ_A * μ_f / (L_A * L_f)) * Real.sqrt (μ_A * μ_f / (L_A * L_f)) =
        μ_A * μ_f / (L_A * L_f) := Real.mul_self_sqrt (by positivity)
    have hsr_le : Real.sqrt (μ_A * μ_f / (L_A * L_f)) ≤ 1 := Real.sqrt_le_one.mpr hratio_le
    have h2η : 2 * coupledDecayParam μ_f L_f μ_A L_A ≤
        (12 / δ_f) * (μ_A * μ_f / (L_A * L_f)) :=
      calc 2 * coupledDecayParam μ_f L_f μ_A L_A
          ≤ 2 * ((6 / δ_f) * (μ_A * μ_f / (L_A * L_f))) := by linarith
        _ = (12 / δ_f) * (μ_A * μ_f / (L_A * L_f)) := by ring
    have h1 : Real.sqrt (2 * coupledDecayParam μ_f L_f μ_A L_A) ≤
        (4 / δ_f) * Real.sqrt (μ_A * μ_f / (L_A * L_f)) := by
      calc Real.sqrt (2 * coupledDecayParam μ_f L_f μ_A L_A)
          ≤ Real.sqrt ((12 / δ_f) * (μ_A * μ_f / (L_A * L_f))) := Real.sqrt_le_sqrt h2η
        _ = (Real.sqrt 12 / Real.sqrt δ_f) * Real.sqrt (μ_A * μ_f / (L_A * L_f)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num)]
        _ ≤ (4 * (1 / δ_f)) * Real.sqrt (μ_A * μ_f / (L_A * L_f)) := by
            have hs12 : Real.sqrt 12 ≤ 4 :=
              (Real.sqrt_le_sqrt (by norm_num : (12 : ℝ) ≤ 4 ^ 2)).trans_eq
                (Real.sqrt_sq (by norm_num))
            have hdiv : Real.sqrt 12 / Real.sqrt δ_f ≤ 4 * (1 / δ_f) := by
              rw [div_eq_mul_one_div]
              exact mul_le_mul hs12 hδ_sq_le (by positivity) (by norm_num)
            exact mul_le_mul_of_nonneg_right hdiv (Real.sqrt_nonneg _)
        _ = (4 / δ_f) * Real.sqrt (μ_A * μ_f / (L_A * L_f)) := by ring
    have h2 : 2 * coupledDecayParam μ_f L_f μ_A L_A ≤
        (12 / δ_f) * Real.sqrt (μ_A * μ_f / (L_A * L_f)) := by
      calc 2 * coupledDecayParam μ_f L_f μ_A L_A
          ≤ (12 / δ_f) * (μ_A * μ_f / (L_A * L_f)) := h2η
        _ = (12 / δ_f) * (Real.sqrt (μ_A * μ_f / (L_A * L_f)) *
              Real.sqrt (μ_A * μ_f / (L_A * L_f))) := by rw [hsq_eq]
        _ ≤ (12 / δ_f) * (1 * Real.sqrt (μ_A * μ_f / (L_A * L_f))) := by gcongr
        _ = (12 / δ_f) * Real.sqrt (μ_A * μ_f / (L_A * L_f)) := by ring
    calc -Real.log (geomDecayRatio (coupledDecayParam μ_f L_f μ_A L_A))
        ≤ Real.sqrt (2 * coupledDecayParam μ_f L_f μ_A L_A) +
            2 * coupledDecayParam μ_f L_f μ_A L_A := neg_log_geomDecayRatio_le hηu_pos
      _ ≤ (4 / δ_f) * Real.sqrt (μ_A * μ_f / (L_A * L_f)) +
            (12 / δ_f) * Real.sqrt (μ_A * μ_f / (L_A * L_f)) := add_le_add h1 h2
      _ = (16 / δ_f) * Real.sqrt (μ_A * μ_f / (L_A * L_f)) := by ring
      _ ≤ (32 / δ_f) * Real.sqrt (μ_A * μ_f / (L_A * L_f)) := by gcongr; norm_num

/-- **Theorem 2 (`\label{thm:lower_bounds}`, Universal Constants & Single United Algorithm)**:
For any condition parameters satisfying `0 < μ_f`, `2 * μ_f ≤ L_f` (`κ_f ≥ 2`), `0 < μ_A ≤ L_A`
(`κ_A ≥ 1`), and `1 ≤ κ_W`, there exist `m ≥ 1`, a connected graph `G` on `3 * m` vertices, a
gossip matrix `W` on `G` with exact spectral condition ratio `κ_W`, and a threshold `α₀ > 0` such
that `fullHardSol m μ_f L_f μ_A L_A` is feasible and globally optimal for the united coupled
problem (`fullHardObj`, `fullConstraintOp`), and **every** single decentralized first-order
algorithm `alg` on `fullDualFriendlyOracleSpec` achieving squared error `≤ ε` (`0 < ε ≤ α₀`) at
node `0` requires at least `(1/32) √(L_f/μ_f) log(α₀/ε)` gradient rounds,
`(1/64) √(L_A/μ_A) √(L_f/μ_f) log(α₀/ε)` matrix-multiplication rounds, and
`(1/1200) √κ_W √(L_A/μ_A) √(L_f/μ_f) log(α₀/ε)` communication rounds. -/
theorem exists_lowerBound_hardInstance {μ_f L_f μ_A L_A κ_W : ℝ}
    (hμf : 0 < μ_f) (h2μLf : 2 * μ_f ≤ L_f) (hμA : 0 < μ_A) (hμLA : μ_A ≤ L_A)
    (hκW : 1 ≤ κ_W) :
    ∃ (m : ℕ) (hm : 1 ≤ m) (G : SimpleGraph (Fin (3 * m)))
      (W : Matrix (Fin (3 * m)) (Fin (3 * m)) ℝ) (α₀ : ℝ),
      let W_op := W.toEuclideanLin.toContinuousLinearMap
      IsGossipMatrix G (lambdaMinPos W_op ^ 2) (lambdaMax W_op ^ 2) W ∧
      lambdaMax W_op / lambdaMinPos W_op = κ_W ∧
      0 < α₀ ∧
      (∑ i : Fin (3 * m),
        fullConstraintOp m μ_A L_A i (fullHardSol m μ_f L_f μ_A L_A i) = 0) ∧
      IsMinOn
        (fun w : Fin (3 * m) → UnitedPrimalSpace ↦
          ∑ i : Fin (3 * m), fullHardObj m μ_f L_f μ_A L_A i (w i))
        {w : Fin (3 * m) → UnitedPrimalSpace |
          ∑ i : Fin (3 * m), fullConstraintOp m μ_A L_A i (w i) = 0}
        (fullHardSol m μ_f L_f μ_A L_A) ∧
      ∀ (alg : FirstOrderDecentralizedAlg (3 * m) G
          (fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A))
        (K : ℕ) {ε : ℝ},
        0 < ε → ε ≤ α₀ →
        ‖alg.iterate K ⟨0, by omega⟩ - fullHardSol m μ_f L_f μ_A L_A ⟨0, by omega⟩‖ ^ 2 ≤ ε →
        (1 / 32 : ℝ) * Real.sqrt (L_f / μ_f) * Real.log (α₀ / ε) ≤
            (gradRoundCount alg.sched K : ℝ) ∧
          (1 / 64 : ℝ) * Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) * Real.log (α₀ / ε) ≤
            (matMulRoundCount alg.sched K : ℝ) ∧
          (1 / 1200 : ℝ) * Real.sqrt κ_W * Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
              Real.log (α₀ / ε) ≤
            (commRoundCount alg.sched K : ℝ) := by
  have hμLf : μ_f < L_f := by linarith
  have hLf : 0 < L_f := hμf.trans hμLf
  have hLA_pos : 0 < L_A := hμA.trans_le hμLA
  have hLB_pos := coupledLB_pos hμA hμLA
  have hηu_pos := coupledDecayParam_pos hμf hμLf hμA hμLA
  have hgap : (1 / 2 : ℝ) * L_f ≤ L_f - μ_f := by linarith
  have hgap_pos : 0 < L_f - μ_f := by linarith
  refine exists_lowerBound_of_scale (s := 1) hμf hμLf hμA hμLA hκW zero_lt_one le_rfl ?_ ?_
  · rw [div_one]
    have hLB_ge := muA_le_coupledLB hμA hμLA
    have hη_le : coupledDecayParam μ_f L_f μ_A L_A ≤ 6 * (μ_f / L_f) := by
      rw [coupledDecayParam_def, div_le_iff₀ (mul_pos hLB_pos hgap_pos)]
      have h1 : 3 * μ_A * μ_f = 6 * (μ_f / L_f) * (μ_A * ((1 / 2 : ℝ) * L_f)) := by
        field_simp [hLf.ne']; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hLB_ge hgap (by positivity) hLB_pos.le)
        (by positivity)
    have hratio_le : μ_f / L_f ≤ 1 := (div_le_one hLf).mpr hμLf.le
    have hsq_eq : Real.sqrt (μ_f / L_f) * Real.sqrt (μ_f / L_f) = μ_f / L_f :=
      Real.mul_self_sqrt (by positivity)
    have hsr_le : Real.sqrt (μ_f / L_f) ≤ 1 := Real.sqrt_le_one.mpr hratio_le
    have h1 : Real.sqrt (2 * coupledDecayParam μ_f L_f μ_A L_A) ≤ 4 * Real.sqrt (μ_f / L_f) := by
      calc Real.sqrt (2 * coupledDecayParam μ_f L_f μ_A L_A)
          ≤ Real.sqrt (12 * (μ_f / L_f)) := Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt 12 * Real.sqrt (μ_f / L_f) := Real.sqrt_mul (by norm_num) _
        _ ≤ 4 * Real.sqrt (μ_f / L_f) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            exact (Real.sqrt_le_sqrt (by norm_num : (12 : ℝ) ≤ 4 ^ 2)).trans_eq
              (Real.sqrt_sq (by norm_num))
    have h2 : 2 * coupledDecayParam μ_f L_f μ_A L_A ≤ 12 * Real.sqrt (μ_f / L_f) := by
      calc 2 * coupledDecayParam μ_f L_f μ_A L_A ≤ 12 * (μ_f / L_f) := by linarith
        _ = 12 * (Real.sqrt (μ_f / L_f) * Real.sqrt (μ_f / L_f)) := by rw [hsq_eq]
        _ ≤ 12 * (1 * Real.sqrt (μ_f / L_f)) := by gcongr
        _ = 12 * Real.sqrt (μ_f / L_f) := by ring
    linarith [neg_log_geomDecayRatio_le hηu_pos]
  · intro hLA3
    rw [div_one]
    have hLB_ge := half_LA_le_coupledLB_of_lt_three hLA_pos.le hLA3
    have hη_le : coupledDecayParam μ_f L_f μ_A L_A ≤ 12 * (μ_A * μ_f / (L_A * L_f)) := by
      rw [coupledDecayParam_def, div_le_iff₀ (mul_pos hLB_pos hgap_pos)]
      have h1 : 3 * μ_A * μ_f =
          12 * (μ_A * μ_f / (L_A * L_f)) * (((1 / 2 : ℝ) * L_A) * ((1 / 2 : ℝ) * L_f)) := by
        field_simp [hLA_pos.ne', hLf.ne']; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hLB_ge hgap (by positivity) hLB_pos.le)
        (by positivity)
    have hratio_le : μ_A * μ_f / (L_A * L_f) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have hsq_eq : Real.sqrt (μ_A * μ_f / (L_A * L_f)) * Real.sqrt (μ_A * μ_f / (L_A * L_f)) =
        μ_A * μ_f / (L_A * L_f) := Real.mul_self_sqrt (by positivity)
    have hsr_le : Real.sqrt (μ_A * μ_f / (L_A * L_f)) ≤ 1 := Real.sqrt_le_one.mpr hratio_le
    have h1 : Real.sqrt (2 * coupledDecayParam μ_f L_f μ_A L_A) ≤
        5 * Real.sqrt (μ_A * μ_f / (L_A * L_f)) := by
      calc Real.sqrt (2 * coupledDecayParam μ_f L_f μ_A L_A)
          ≤ Real.sqrt (24 * (μ_A * μ_f / (L_A * L_f))) := Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt 24 * Real.sqrt (μ_A * μ_f / (L_A * L_f)) := Real.sqrt_mul (by norm_num) _
        _ ≤ 5 * Real.sqrt (μ_A * μ_f / (L_A * L_f)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            exact (Real.sqrt_le_sqrt (by norm_num : (24 : ℝ) ≤ 5 ^ 2)).trans_eq
              (Real.sqrt_sq (by norm_num))
    have h2 : 2 * coupledDecayParam μ_f L_f μ_A L_A ≤
        24 * Real.sqrt (μ_A * μ_f / (L_A * L_f)) := by
      calc 2 * coupledDecayParam μ_f L_f μ_A L_A
          ≤ 24 * (μ_A * μ_f / (L_A * L_f)) := by linarith
        _ = 24 * (Real.sqrt (μ_A * μ_f / (L_A * L_f)) *
              Real.sqrt (μ_A * μ_f / (L_A * L_f))) := by rw [hsq_eq]
        _ ≤ 24 * (1 * Real.sqrt (μ_A * μ_f / (L_A * L_f))) := by gcongr
        _ = 24 * Real.sqrt (μ_A * μ_f / (L_A * L_f)) := by ring
    linarith [neg_log_geomDecayRatio_le hηu_pos, Real.sqrt_nonneg (μ_A * μ_f / (L_A * L_f))]

/-- Outer-quantified universal-constant formulation of Theorem 2 (`∃ c_f c_A c_W > 0, ∀ μ_f L_f
μ_A L_A κ_W, ...`), proving that the `Ω(·)` constants are strictly independent of all problem and
network condition numbers on `2 * μ_f ≤ L_f`, `0 < μ_A ≤ L_A`, `1 ≤ κ_W`. -/
theorem exists_universal_consts_lowerBound_hardInstance :
    ∃ (c_f : ℝ) (_ : 0 < c_f) (c_A : ℝ) (_ : 0 < c_A) (c_W : ℝ) (_ : 0 < c_W),
      ∀ {μ_f L_f μ_A L_A κ_W : ℝ},
        0 < μ_f → 2 * μ_f ≤ L_f → 0 < μ_A → μ_A ≤ L_A → 1 ≤ κ_W →
        ∃ (m : ℕ) (hm : 1 ≤ m) (G : SimpleGraph (Fin (3 * m)))
          (W : Matrix (Fin (3 * m)) (Fin (3 * m)) ℝ) (α₀ : ℝ),
          let W_op := W.toEuclideanLin.toContinuousLinearMap
          IsGossipMatrix G (lambdaMinPos W_op ^ 2) (lambdaMax W_op ^ 2) W ∧
          lambdaMax W_op / lambdaMinPos W_op = κ_W ∧
          0 < α₀ ∧
          ∀ (alg : FirstOrderDecentralizedAlg (3 * m) G
              (fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A))
            (K : ℕ) {ε : ℝ},
            0 < ε → ε ≤ α₀ →
            ‖alg.iterate K ⟨0, by omega⟩ - fullHardSol m μ_f L_f μ_A L_A ⟨0, by omega⟩‖ ^ 2 ≤ ε →
            c_f * Real.sqrt (L_f / μ_f) * Real.log (α₀ / ε) ≤
                (gradRoundCount alg.sched K : ℝ) ∧
              c_A * Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) * Real.log (α₀ / ε) ≤
                (matMulRoundCount alg.sched K : ℝ) ∧
              c_W * Real.sqrt κ_W * Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
                  Real.log (α₀ / ε) ≤
                (commRoundCount alg.sched K : ℝ) := by
  refine ⟨1 / 32, by norm_num, 1 / 64, by norm_num, 1 / 1200, by norm_num,
    fun hμf h2μLf hμA hμLA hκW ↦ ?_⟩
  obtain ⟨m, hm, G, W, α₀, hgossip, hratio, hα₀, _, _, hbd⟩ :=
    exists_lowerBound_hardInstance hμf h2μLf hμA hμLA hκW
  exact ⟨m, hm, G, W, α₀, hgossip, hratio, hα₀, hbd⟩

/-- General-domain single-algorithm lower bound covering all `0 < μ_f < L_f` (including
`1 < L_f / μ_f < 2`), `0 < μ_A ≤ L_A`, and `1 ≤ κ_W`, with explicit prefactor scaling
`(L_f - μ_f) / L_f` reflecting logarithmic contraction as `L_f / μ_f → 1⁺`. -/
theorem exists_lowerBound_hardInstance_all_cond {μ_f L_f μ_A L_A κ_W : ℝ}
    (hμf : 0 < μ_f) (hμLf : μ_f < L_f) (hμA : 0 < μ_A) (hμLA : μ_A ≤ L_A)
    (hκW : 1 ≤ κ_W) :
    let δ_f := (L_f - μ_f) / L_f;
    ∃ (m : ℕ) (hm : 1 ≤ m) (G : SimpleGraph (Fin (3 * m)))
      (W : Matrix (Fin (3 * m)) (Fin (3 * m)) ℝ) (α₀ : ℝ),
      let W_op := W.toEuclideanLin.toContinuousLinearMap
      IsGossipMatrix G (lambdaMinPos W_op ^ 2) (lambdaMax W_op ^ 2) W ∧
      lambdaMax W_op / lambdaMinPos W_op = κ_W ∧ 0 < α₀ ∧
      ∀ (algU : FirstOrderDecentralizedAlg (3 * m) G
          (fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A)) (k : ℕ) {ε : ℝ},
        0 < ε → ε ≤ α₀ →
        ‖algU.iterate k ⟨0, by omega⟩ -
            fullHardSol m μ_f L_f μ_A L_A ⟨0, by omega⟩‖ ^ 2 ≤ ε →
        (δ_f / 32) * Real.sqrt (L_f / μ_f) * Real.log (α₀ / ε) ≤
            (gradRoundCount algU.sched k : ℝ) ∧
          (δ_f / 64) * Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) * Real.log (α₀ / ε) ≤
            (matMulRoundCount algU.sched k : ℝ) ∧
          (δ_f / 1200) * Real.sqrt κ_W * Real.sqrt (L_A / μ_A) * Real.sqrt (L_f / μ_f) *
              Real.log (α₀ / ε) ≤
            (commRoundCount algU.sched k : ℝ) := by
  intro δ_f
  have hLf : 0 < L_f := hμf.trans hμLf
  have hδ0 : 0 < δ_f := div_pos (sub_pos.mpr hμLf) hLf
  have hδ1 : δ_f ≤ 1 := (div_le_one hLf).mpr (by linarith)
  have hsc := neg_log_coupled_scale hμf hμLf hμA hμLA
  obtain ⟨m, hm, G, W, α₀, hgossip, hratio, hα₀, _, _, hbd⟩ :=
    exists_lowerBound_of_scale hμf hμLf hμA hμLA hκW hδ0 hδ1 hsc.1 hsc.2
  exact ⟨m, hm, G, W, α₀, hgossip, hratio, hα₀, hbd⟩

/-- Steepest-descent contraction as `L_f / μ_f → 1⁺`: for any self-adjoint bounded Hessian `Q` on a
real Hilbert space `E` with spectrum in `[μ_f, L_f]` (`0 < μ_f ≤ L_f`), a single gradient step
`x_1 = x_0 - (2 / (L_f + μ_f)) (Q x_0 - b)` from `x_0 = 0` toward a minimizer `x^*` solving
`Q x^* = b` satisfies `‖x_1 - x^*‖² ≤ ((L_f - μ_f) / (L_f + μ_f))² ‖x^*‖²`, demonstrating why any
`Ω(√(L_f / μ_f) log(α₀ / ε))` lower bound requires `L_f / μ_f` bounded away from `1` when constants
are independent of `(μ_f, L_f)`. -/
theorem quadratic_one_gradStep_contraction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Q : E →L[ℝ] E} {μ_f L_f : ℝ} (hμf : 0 < μ_f) (hμLf : μ_f ≤ L_f)
    (hsym : ∀ u v : E, ⟪Q u, v⟫_ℝ = ⟪u, Q v⟫_ℝ)
    (hspec : ∀ u : E, μ_f * ‖u‖ ^ 2 ≤ ⟪u, Q u⟫_ℝ ∧ ⟪u, Q u⟫_ℝ ≤ L_f * ‖u‖ ^ 2)
    (xStar : E) :
    let step := (2 / (L_f + μ_f)) • Q xStar
    ‖step - xStar‖ ^ 2 ≤ ((L_f - μ_f) / (L_f + μ_f)) ^ 2 * ‖xStar‖ ^ 2 := by
  intro step
  have hsum_pos : 0 < L_f + μ_f := by linarith
  let R : E →L[ℝ] E := Q - ((L_f + μ_f) / 2) • ContinuousLinearMap.id ℝ E
  have hR_sym : ∀ u v : E, ⟪R u, v⟫_ℝ = ⟪u, R v⟫_ℝ := fun u v ↦ by
    simp only [R, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hsym u v]
  have hR_abs : ∀ u : E, |⟪u, R u⟫_ℝ| ≤ ((L_f - μ_f) / 2) * ‖u‖ ^ 2 := fun u ↦ by
    have hb := hspec u
    have hexp : ⟪u, R u⟫_ℝ = ⟪u, Q u⟫_ℝ - ((L_f + μ_f) / 2) * ‖u‖ ^ 2 := by
      simp [R, inner_sub_right, inner_smul_right]
    rw [hexp, abs_le]
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hR_norm : ∀ v : E, ‖R v‖ ^ 2 ≤ ((L_f - μ_f) / 2) ^ 2 * ‖v‖ ^ 2 := fun v ↦ by
    by_cases hv : R v = 0
    · rw [hv, norm_zero, zero_pow two_ne_zero]; positivity
    · have hn_pos : 0 < ‖R v‖ := norm_pos_iff.mpr hv
      have h1 : ‖R v‖ ^ 2 = ⟪v, R (R v)⟫_ℝ := by
        rw [← hR_sym v (R v), real_inner_self_eq_norm_sq]
      by_cases hv0 : v = 0
      · simp [hv0]
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        let t := ‖v‖ / ‖R v‖
        have hplus := (abs_le.mp (hR_abs (v + t • R v))).2
        have hminus := (abs_le.mp (hR_abs (v - t • R v))).1
        have hdiff : ⟪v + t • R v, R (v + t • R v)⟫_ℝ - ⟪v - t • R v, R (v - t • R v)⟫_ℝ =
            4 * t * ‖R v‖ ^ 2 := by
          simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
            inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
          have hs1 : ⟪R v, R v⟫_ℝ = ‖R v‖ ^ 2 := real_inner_self_eq_norm_sq (R v)
          have hs2 : ⟪v, R (R v)⟫_ℝ = ‖R v‖ ^ 2 := h1.symm
          have hs3 : ⟪R v, R (R v)⟫_ℝ = ⟪R (R v), R v⟫_ℝ := real_inner_comm (R (R v)) (R v)
          rw [hs1, hs2]; ring
        have hnsum : ‖v + t • R v‖ ^ 2 + ‖v - t • R v‖ ^ 2 = 4 * ‖v‖ ^ 2 := by
          have hp := parallelogram_law_with_norm ℝ v (t • R v)
          have htn : ‖t • R v‖ = ‖v‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ t)]
            dsimp [t]; exact div_mul_cancel₀ ‖v‖ hn_pos.ne'
          rw [htn] at hp; linarith
        have hub : 4 * t * ‖R v‖ ^ 2 ≤ ((L_f - μ_f) / 2) * (4 * ‖v‖ ^ 2) := by
          calc 4 * t * ‖R v‖ ^ 2
              ≤ ((L_f - μ_f) / 2) * ‖v + t • R v‖ ^ 2 +
                  ((L_f - μ_f) / 2) * ‖v - t • R v‖ ^ 2 := by linarith
            _ = ((L_f - μ_f) / 2) * (‖v + t • R v‖ ^ 2 + ‖v - t • R v‖ ^ 2) := by ring
            _ = ((L_f - μ_f) / 2) * (4 * ‖v‖ ^ 2) := by rw [hnsum]
        have htlhs : t * ‖R v‖ ^ 2 = ‖v‖ * ‖R v‖ := by
          dsimp [t]; field_simp [hn_pos.ne']
        have hineq : ‖v‖ * ‖R v‖ ≤ ((L_f - μ_f) / 2) * ‖v‖ ^ 2 := by linarith
        have hle_rv : ‖R v‖ ≤ ((L_f - μ_f) / 2) * ‖v‖ :=
          le_of_mul_le_mul_left (by rw [sq] at hineq; linarith) hv_pos
        calc ‖R v‖ ^ 2 ≤ (((L_f - μ_f) / 2) * ‖v‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hle_rv 2
          _ = ((L_f - μ_f) / 2) ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ 2
  have hstep_eq : step - xStar = (2 / (L_f + μ_f)) • R xStar := by
    dsimp [step, R]
    rw [sub_apply, smul_sub, smul_apply, ContinuousLinearMap.id_apply, smul_smul]
    have hc : (2 / (L_f + μ_f)) * ((L_f + μ_f) / 2) = 1 := by field_simp [hsum_pos.ne']
    rw [hc, one_smul]
  rw [hstep_eq, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  calc (2 / (L_f + μ_f)) ^ 2 * ‖R xStar‖ ^ 2
      ≤ (2 / (L_f + μ_f)) ^ 2 * (((L_f - μ_f) / 2) ^ 2 * ‖xStar‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hR_norm xStar) (sq_nonneg _)
    _ = ((L_f - μ_f) / (L_f + μ_f)) ^ 2 * ‖xStar‖ ^ 2 := by field_simp [hsum_pos.ne']

end Papers.arxiv_2407_02020
